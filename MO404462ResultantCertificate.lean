import MO404462PolynomialCertificate
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Reflect exact rational resultants using polynomial division.
The computation uses coefficient lists, while soundness uses Mathlib's
Sylvester resultant and its product over the roots of a splitting field. -/

namespace MO404462Q1.PolynomialCertificate

open Polynomial

def listDegree (v : List ℚ) : ℕ := v.length - 1

def listLeadingCoeff (v : List ℚ) : ℚ := v[listDegree v]?.getD 0

def IsTrimmed (v : List ℚ) : Prop := v = [] ∨ listLeadingCoeff v ≠ 0

instance (v : List ℚ) : Decidable (IsTrimmed v) := inferInstanceAs (Decidable (_ ∨ _))

theorem polynomial_coeff (v : List ℚ) (n : ℕ) :
    (polynomial v).coeff n = v[n]?.getD 0 := by
  induction v generalizing n with
  | nil => simp [polynomial]
  | cons a as ih =>
    cases n with
    | zero => simp [polynomial]
    | succ n =>
      simp [polynomial, coeff_X_mul, ih]

theorem polynomial_degree (v : List ℚ) (h : IsTrimmed v) :
    (polynomial v).natDegree = listDegree v := by
  rcases h with rfl | hv
  · simp [polynomial, listDegree]
  apply Nat.le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [polynomial_coeff]
    have he : v.length ≤ n := by unfold listDegree at hn; omega
    simp [List.getElem?_eq_none_iff.mpr he]
  · apply le_natDegree_of_ne_zero
    rwa [polynomial_coeff]

theorem polynomial_leadingCoeff (v : List ℚ) (h : IsTrimmed v) :
    (polynomial v).leadingCoeff = listLeadingCoeff v := by
  rw [← coeff_natDegree, polynomial_degree v h, polynomial_coeff]
  rfl

/-- Replacing the first polynomial by a remainder only changes the resultant
by the leading-coefficient and interchange factors. -/
theorem resultant_of_remainder (f g r : ℚ[X]) (hr : r.natDegree ≤ f.natDegree)
    (he : ∀ x : g.SplittingField, aeval x g = 0 → aeval x f = aeval x r) :
    f.resultant g = (-1) ^ (f.natDegree * g.natDegree) *
      g.leadingCoeff ^ (f.natDegree - r.natDegree) * g.resultant r := by
  rw [resultant_comm, mul_assoc]
  congr 1
  let F := g.SplittingField
  let φ : ℚ →+* F := algebraMap ℚ F
  apply φ.injective
  have hd (p : ℚ[X]) : (p.map φ).natDegree = p.natDegree := natDegree_map _
  have hl : (g.map φ).leadingCoeff = φ g.leadingCoeff := leadingCoeff_map_of_injective φ.injective _
  have hs : (g.map φ).Splits := SplittingField.splits g
  have hp : ((g.map φ).roots.map (f.map φ).eval).prod =
      ((g.map φ).roots.map (r.map φ).eval).prod := by
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    rw [mem_roots'] at hx
    simpa only [φ, eval_map_algebraMap] using he x (by simpa only [φ, IsRoot.def, eval_map_algebraMap] using hx.2)
  rw [← resultant_map_map, map_mul, map_pow, ← resultant_map_map,
    ← hd g, ← hd f, ← hd r]
  rw [resultant_eq_prod_eval _ _ _ le_rfl hs, resultant_eq_prod_eval _ _ _ le_rfl hs,
    hp, ← hl, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by simpa only [hd] using hr)]

def remainderCoeffs (f g : List ℚ) : List ℚ :=
  reduce (scale (listLeadingCoeff g)⁻¹ g) f

/-- Fuel bounds the Euclidean steps. Shape checks ensure that the coefficient
lists used for degree and leading coefficient calculations have been trimmed. -/
def resultantCoeffs : ℕ → List ℚ → List ℚ → Option ℚ
  | 0, _, _ => none
  | fuel + 1, f, g =>
    if IsTrimmed f ∧ IsTrimmed g then
      if listDegree g = 0 then some ((g[0]?.getD 0) ^ listDegree f)
      else
        let r := remainderCoeffs f g
        if listDegree r ≤ listDegree f ∧ IsTrimmed r then
          (resultantCoeffs fuel g r).map fun z =>
            (-1) ^ (listDegree f * listDegree g) *
              listLeadingCoeff g ^ (listDegree f - listDegree r) * z
        else none
    else none

theorem resultantCoeffs_spec (fuel : ℕ) (f g : List ℚ) (a : ℚ)
    (h : resultantCoeffs fuel f g = some a) :
    (polynomial f).resultant (polynomial g) = a := by
  induction fuel generalizing f g a with
  | zero => simp [resultantCoeffs] at h
  | succ fuel ih =>
    simp only [resultantCoeffs] at h
    split at h <;> rename_i hfg
    · split at h <;> rename_i hg
      · have ha := Option.some.inj h
        rw [polynomial_degree f hfg.1, polynomial_degree g hfg.2, hg,
          resultant_zero_right_deg, polynomial_coeff, ha]
      · let r := remainderCoeffs f g
        change (if listDegree r ≤ listDegree f ∧ IsTrimmed r then
          (resultantCoeffs fuel g r).map (fun z =>
            (-1 : ℚ) ^ (listDegree f * listDegree g) *
              listLeadingCoeff g ^ (listDegree f - listDegree r) * z)
          else none) = _ at h
        split at h <;> rename_i hrf
        · cases he : resultantCoeffs fuel g r with
          | none => simp [he] at h
          | some z =>
            have ha : (-1 : ℚ) ^ (listDegree f * listDegree g) *
                  listLeadingCoeff g ^ (listDegree f - listDegree r) * z = a := by
              simpa only [he, Option.map_some, Option.some.injEq] using h
            have hh := ih g r z he
            have hdeg : (polynomial r).natDegree ≤ (polynomial f).natDegree := by
              simpa only [polynomial_degree f hfg.1, polynomial_degree r hrf.2] using hrf.1
            rw [resultant_of_remainder _ _ (polynomial r) hdeg, hh,
              polynomial_degree f hfg.1, polynomial_degree g hfg.2,
              polynomial_degree r hrf.2, polynomial_leadingCoeff g hfg.2, ha]
            intro x hx
            have hz : aeval x (polynomial (scale (listLeadingCoeff g)⁻¹ g)) = 0 := by
              rw [polynomial_scale, map_mul, hx, mul_zero]
            exact (aeval_reduceStep hz _ _ f).symm
        · simp at h
    · simp at h

end MO404462Q1.PolynomialCertificate
