import OMAStatements.S_mo_404462
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Discriminant
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Ideal.Int
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.NumberField.Discriminant.Different

section

/-! Rational polynomial identities checked by reduction of coefficient lists.
The soundness argument uses only that the modulus vanishes at the evaluation point. -/

namespace MO404462Q1.PolynomialCertificate

open Polynomial

noncomputable def polynomial : List ℚ → ℚ[X]
  | [] => 0
  | a :: as => C a + X * polynomial as

def add : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: add as bs

def scale (c : ℚ) (as : List ℚ) : List ℚ := as.map (c * ·)

def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, bs => add (scale a bs) (0 :: mul as bs)

def trim : List ℚ → List ℚ
  | [] => []
  | a :: as =>
    let tail := trim as
    if a = 0 ∧ tail = [] then [] else a :: tail

def reduceStep (m : List ℚ) (n : ℕ) : ℕ → List ℚ → List ℚ
  | 0, v => trim v
  | d + 1, v =>
    let c := v[d + n]?.getD 0
    reduceStep m n d (add v (List.replicate d 0 ++ scale (-c) m))

def reduce (m v : List ℚ) : List ℚ :=
  reduceStep m (m.length - 1) (v.length + 1 - m.length) v

def composeMod (m f x : List ℚ) : List ℚ :=
  f.foldr (fun a acc => reduce m (add [a] (mul x acc))) []

theorem polynomial_add (v w : List ℚ) : polynomial (add v w) = polynomial v + polynomial w := by
  induction v generalizing w with
  | nil => simp [add, polynomial]
  | cons a as ih =>
    cases w with
    | nil => simp [add, polynomial]
    | cons b bs => simp only [add, polynomial, map_add, ih]; ring

theorem polynomial_scale (a : ℚ) (v : List ℚ) :
    polynomial (scale a v) = C a * polynomial v := by
  induction v with
  | nil => simp [scale, polynomial]
  | cons b bs ih =>
    change C (a * b) + X * polynomial (scale a bs) = _
    rw [ih, map_mul]
    simp only [polynomial]
    ring

theorem polynomial_mul (v w : List ℚ) : polynomial (mul v w) = polynomial v * polynomial w := by
  induction v with
  | nil => simp [mul, polynomial]
  | cons a as ih => simp only [mul, polynomial_add, polynomial_scale, polynomial,
      map_zero, zero_add, ih]; ring

theorem polynomial_trim (v : List ℚ) : polynomial (trim v) = polynomial v := by
  induction v with
  | nil => rfl
  | cons a as ih =>
    simp only [trim]
    split
    · rename_i h
      rw [h.1, polynomial, polynomial, map_zero, zero_add, ← ih, h.2, polynomial, mul_zero]
    · rw [polynomial, polynomial, ih]

theorem polynomial_shift (n : ℕ) (v : List ℚ) :
    polynomial (List.replicate n 0 ++ v) = X ^ n * polynomial v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, polynomial, ih, pow_succ', mul_assoc]

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem aeval_reduceStep {m : List ℚ} {x : A} (hm : aeval x (polynomial m) = 0)
    (n d : ℕ) (v : List ℚ) :
    aeval x (polynomial (reduceStep m n d v)) = aeval x (polynomial v) := by
  induction d generalizing v with
  | zero => simp only [reduceStep, polynomial_trim]
  | succ d ih =>
    simp only [reduceStep, ih, polynomial_add, polynomial_shift, polynomial_scale,
      map_add, map_mul, hm, mul_zero, add_zero]

theorem aeval_composeMod {m : List ℚ} {x : A} (hm : aeval x (polynomial m) = 0)
    (f v : List ℚ) :
    aeval x (polynomial (composeMod m f v)) = aeval (aeval x (polynomial v)) (polynomial f) := by
  induction f with
  | nil => simp [composeMod, polynomial]
  | cons a as ih =>
    change aeval x (polynomial (reduce m (add [a] (mul v (composeMod m as v))))) = _
    simp only [reduce, aeval_reduceStep hm, polynomial, polynomial_add, polynomial_mul,
      map_add, map_mul, mul_zero, add_zero, aeval_C, aeval_X, ih]

theorem zero_of_composeMod {m f v : List ℚ} (h : composeMod m f v = []) {x : A}
    (hm : aeval x (polynomial m) = 0) :
    aeval (aeval x (polynomial v)) (polynomial f) = 0 := by
  rw [← aeval_composeMod hm, h, polynomial, map_zero]

end MO404462Q1.PolynomialCertificate

end

section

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

end

section

/-! Divisibility of the discriminant by comparison with integral families. -/

open NumberField Matrix Module
open scoped NumberField

namespace MO404462Q1

/-- A full-size integral family has discriminant divisible by the field
discriminant. No integral basis of the field has to be computed. -/
theorem discr_integralFamily_eq_sq_mul {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : Module.finrank ℚ K = Fintype.card ι) (a : ι → 𝓞 K) :
    ∃ d : ℤ, Algebra.discr ℤ a = d ^ 2 * discr K := by
  classical
  let b₀ := RingOfIntegers.basis K
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b₀, RingOfIntegers.rank, hn]
  let e := Fintype.equivOfCardEq hc
  let b : Basis (ι) ℤ (𝓞 K) := b₀.reindex e
  let P : Matrix (ι) (ι) ℤ := fun i j => b.repr (a i) j
  have hb : Algebra.discr ℤ b = discr K := by
    change Algebra.discr ℤ (b₀.reindex e : ι → 𝓞 K) = discr K
    rw [Basis.coe_reindex, Algebra.discr_reindex]
  have ha : P.map (algebraMap ℤ (𝓞 K)) *ᵥ (b : ι → 𝓞 K) = a := by
    funext i
    change (∑ j, algebraMap ℤ (𝓞 K) (b.repr (a i) j) * b j) = a i
    simpa only [Algebra.smul_def] using b.sum_repr (a i)
  exact ⟨P.det, by rw [← ha, Algebra.discr_of_matrix_mulVec, hb]⟩

theorem discr_dvd_integralFamily {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (hn : Module.finrank ℚ K = n) (a : Fin n → 𝓞 K) :
    discr K ∣ Algebra.discr ℤ a := by
  obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (hn.trans (Fintype.card_fin n).symm) a
  rw [h]
  exact dvd_mul_left _ _

/-- Candidate discriminants of the three full-rank orders, computed by the
arithmetic verifier. The gcd check needs only exact integer arithmetic. -/
def primitiveOrderDiscriminant : ℤ :=
  3624673508632837516162691455850260708918897821765022355241723731659977430826640246543838473877146110070064111602553097032608992373742105836042992035241817580217129040277133249183330618482616608422913740378379074369855578271650859680396767851100818787443582058363451664944821460454507780303257255112170480307087366964918616064

def orderDiscriminantAtTwo : ℤ := 3^6 * 163^28

def orderDiscriminantAtThree : ℤ := 2^24 * 163^28

theorem gcd_order_discriminants :
    Int.gcd primitiveOrderDiscriminant (Int.gcd orderDiscriminantAtTwo orderDiscriminantAtThree) =
      163^16 := by decide +kernel

/-- It suffices to verify the three order discriminants to bound the field
discriminant. -/
theorem discr_bound_of_three_integralFamilies {K : Type*} [Field K] [NumberField K]
    (hn : Module.finrank ℚ K = 24) (a b c : Fin 24 → 𝓞 K)
    (ha : Algebra.discr ℤ a = primitiveOrderDiscriminant)
    (hb : Algebra.discr ℤ b = orderDiscriminantAtTwo)
    (hc : Algebra.discr ℤ c = orderDiscriminantAtThree) :
    (discr K).natAbs ≤ 163^16 := by
  have da := ha ▸ discr_dvd_integralFamily hn a
  have db := hb ▸ discr_dvd_integralFamily hn b
  have dc := hc ▸ discr_dvd_integralFamily hn c
  have hp := Int.dvd_coe_gcd da (Int.dvd_coe_gcd db dc)
  rw [gcd_order_discriminants] at hp
  exact Nat.le_of_dvd (by decide)
    (Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hp))

end MO404462Q1

end

section

/-! Irreducibility via cubic and octic subfields. -/

open Polynomial
namespace MO404462Q1

noncomputable section

def cubic {R : Type*} [Ring R] : R[X] := X^3 - 11*X^2 - 14*X - 1

def quartic {R : Type*} [Semiring R] : R[X] := X^4 + 9*X^3 + 23*X^2 + 14*X + 1

def octic {R : Type*} [Semiring R] : R[X] := X^8 + 9*X^6 + 23*X^4 + 14*X^2 + 1

private theorem linear_has_root {F : Type*} [Field F] {p : F[X]} (h : p.natDegree = 1) :
    ∃ x, p.IsRoot x := by
  apply exists_root_of_degree_eq_one
  rw [degree_eq_natDegree (by intro hp; simp [hp] at h), h]
  rfl

private theorem cubic₂_no_root (x : ZMod 2) : ¬ (cubic : (ZMod 2)[X]).IsRoot x := by
  unfold IsRoot cubic
  rw [eval_sub, eval_sub, eval_sub, eval_mul, eval_mul, eval_pow, eval_pow, eval_X, eval_one,
    eval_ofNat, eval_ofNat]
  fin_cases x <;> decide

theorem cubic_mod_two_irreducible : Irreducible (cubic : (ZMod 2)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (cubic : (ZMod 2)[X]).natDegree = 3 := by unfold cubic; compute_degree!
    simp [h]
  · exact cubic₂_no_root

theorem cubic_irreducible : Irreducible (cubic : ℚ[X]) := by
  have hm : (cubic : ℤ[X]).Monic := by unfold cubic; monicity!
  have hd : (cubic : ℤ[X]).natDegree = 3 := by unfold cubic; compute_degree!
  have hneq : (cubic : ℤ[X]) ≠ 1 := by
    intro h
    simp [h] at hd
  have hi : Irreducible (cubic : ℤ[X]) := by
    apply (hm.irreducible_iff_lt_natDegree_lt hneq).2
    intro r hr hdr huv
    have hpos : r.natDegree ∈ Finset.Ioc 0 1 := by simpa [hd] using hdr
    have hd₁ : r.natDegree = 1 := by simp at hpos; omega
    have hdiv := map_dvd (Int.castRingHom (ZMod 2)) huv
    have hc : map (Int.castRingHom (ZMod 2)) (cubic : ℤ[X]) = cubic := by simp [cubic]
    rw [hc] at hdiv
    have hqr := hr.natDegree_map (Int.castRingHom (ZMod 2))
    obtain ⟨a, ha⟩ := linear_has_root (hqr.trans hd₁)
    exact cubic₂_no_root a (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans hdiv))
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  simpa [cubic] using h

private def cubic₂ : (ZMod 2)[X] := X^3 + X + 1

private theorem cubic₂_aux_irreducible : Irreducible cubic₂ := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : cubic₂.natDegree = 3 := by unfold cubic₂; compute_degree!
    simp [h]
  · intro x
    unfold IsRoot cubic₂
    rw [eval_add, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

private theorem quartic_mod_two : (quartic : (ZMod 2)[X]) = (X + 1) * cubic₂ := by
  have h₉ : (9 : (ZMod 2)[X]) = 1 := by
    change C (9 : ZMod 2) = C 1
    congr 1
  have h₂₃ : (23 : (ZMod 2)[X]) = 1 := by
    change C (23 : ZMod 2) = C 1
    congr 1
  have h₁₄ : (14 : (ZMod 2)[X]) = 0 := by
    change C (14 : ZMod 2) = 0
    rw [show (14 : ZMod 2) = 0 by decide, C_0]
  have h₂ : (2 : (ZMod 2)[X]) = 0 := by
    change C (2 : ZMod 2) = 0
    rw [show (2 : ZMod 2) = 0 by decide, C_0]
  rw [quartic, cubic₂, h₉, h₂₃, h₁₄]
  calc
    _ = (X + 1) * (X^3 + X + 1) - (2 : (ZMod 2)[X]) * X := by ring
    _ = _ := by rw [h₂]; simp

private theorem quartic_mod_five_no_root (u : ZMod 5) : ¬ (quartic : (ZMod 5)[X]).IsRoot u := by
  unfold IsRoot quartic
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
  fin_cases u <;> decide

theorem quartic_irreducible : Irreducible (quartic : ℚ[X]) := by
  let : Fact (1 < 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : (quartic : ℤ[X]).Monic := by unfold quartic; monicity!
  have hd : (quartic : ℤ[X]).natDegree = 4 := by unfold quartic; compute_degree!
  have hneq : (quartic : ℤ[X]) ≠ 1 := by
    intro h
    simp [h] at hd
  have hi : Irreducible (quartic : ℤ[X]) := by
    apply (hm.irreducible_iff_lt_natDegree_lt hneq).2
    intro r hr hdr hdiv
    have hdeg : r.natDegree ∈ Finset.Ioc 0 2 := by simpa [hd] using hdr
    simp only [Finset.mem_Ioc] at hdeg
    obtain h₁ | h₂ : r.natDegree = 1 ∨ r.natDegree = 2 := by omega
    · let φ := Int.castRingHom (ZMod 5)
      have hc : map φ (quartic : ℤ[X]) = quartic := by simp [φ, quartic]
      obtain ⟨a, ha⟩ := linear_has_root ((hr.natDegree_map φ).trans h₁)
      have hmdiv : r.map φ ∣ (quartic : (ZMod 5)[X]) := by
        rw [← hc]
        exact map_dvd φ hdiv
      exact quartic_mod_five_no_root a
        (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans hmdiv))
    · obtain ⟨s, hs⟩ := hdiv
      have hrs : (r * s).Monic := hs ▸ hm
      have hsM : s.Monic := hr.of_mul_monic_left hrs
      have hsD : s.natDegree = 2 := by
        have hh := hr.natDegree_mul hsM
        rw [← hs, hd, h₂] at hh
        omega
      let φ := Int.castRingHom (ZMod 2)
      have hc : map φ (quartic : ℤ[X]) = quartic := by simp [φ, quartic]
      have hfac : (quartic : (ZMod 2)[X]) = r.map φ * s.map φ := by
        rw [← hc, hs, Polynomial.map_mul]
      have hpd : cubic₂ ∣ r.map φ * s.map φ := by
        rw [← hfac, quartic_mod_two]
        exact dvd_mul_left _ _
      have hdc : cubic₂.natDegree = 3 := by unfold cubic₂; compute_degree!
      obtain h | h := cubic₂_aux_irreducible.prime.dvd_mul.mp hpd
      · have hh := natDegree_le_of_dvd h (hr.map φ).ne_zero
        rw [hdc, hr.natDegree_map, h₂] at hh
        omega
      · have hh := natDegree_le_of_dvd h (hsM.map φ).ne_zero
        rw [hdc, hsM.natDegree_map, hsD] at hh
        omega
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  simpa [quartic] using h

private theorem quartic_real_root : ∃ x : ℝ, aeval x (quartic : ℚ[X]) = 0 := by
  let g := fun t : ℝ => t^4 + 9*t^3 + 23*t^2 + 14*t + 1
  have hc : Continuous g := by unfold g; fun_prop
  have hm : g (-1) ≥ 0 := by norm_num [g]
  have hp : g (-1/2) ≤ 0 := by norm_num [g]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ -1/2 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (g (-1/2)) (g (-1)) from ⟨hp, hm⟩)
  exact ⟨x, by simpa only [g, quartic, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one] using hx⟩

theorem octic_no_real_root (x : ℝ) : aeval x (octic : ℚ[X]) ≠ 0 := by
  have hp : 0 < x^8 + 9*x^6 + 23*x^4 + 14*x^2 + 1 := by positivity
  simpa only [octic, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one] using hp.ne'

theorem degree_dvd_of_root {A : Type*} [Field A] [Algebra ℚ A]
    {f : ℚ[X]} (hf : Irreducible f) {x : A} (hx : aeval x f = 0) :
    f.natDegree ∣ Module.finrank ℚ A := by
  have hc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  have hm := minpoly.Irreducible.eq_minpoly hf hx
  have hne : minpoly ℚ x ≠ 0 := by
    intro h
    exact hf.ne_zero (by rw [hm, h, mul_zero])
  have hi : IsIntegral ℚ x := by
    by_contra h
    exact hne (minpoly.eq_zero h)
  rw [hm, natDegree_C_mul hc]
  exact minpoly.degree_dvd hi

theorem aeval_adjoinRoot_of_dvd {f r : ℚ[X]} (hd : r ∣ f) :
    aeval (AdjoinRoot.root r) f = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  exact hd

theorem octic_irreducible : Irreducible (octic : ℚ[X]) := by
  have h₈ : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have h₄ : (quartic : ℚ[X]).natDegree = 4 := by unfold quartic; compute_degree!
  have ho0 : (octic : ℚ[X]) ≠ 0 := by intro h; simp [h] at h₈
  obtain ⟨r, hr, hd⟩ := exists_irreducible_of_natDegree_pos
    (show 0 < (octic : ℚ[X]).natDegree by omega)
  let : Fact (Irreducible r) := ⟨hr⟩
  let α := AdjoinRoot.root r
  have hα : aeval α (octic : ℚ[X]) = 0 := aeval_adjoinRoot_of_dvd hd
  have hβ : aeval (α^2) (quartic : ℚ[X]) = 0 := by
    convert hα using 1
    simp only [quartic, octic, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    ring
  have hf : Module.finrank ℚ (AdjoinRoot r) = r.natDegree := finrank_quotient_span_eq_natDegree
  have hd₄ := degree_dvd_of_root quartic_irreducible hβ
  rw [hf, h₄] at hd₄
  have hb := natDegree_le_of_dvd hd ho0
  have hp := hr.natDegree_pos
  have he : r.natDegree = 4 ∨ r.natDegree = 8 := by omega
  rcases he with he | he
  · exfalso
    let : Fact (Irreducible (quartic : ℚ[X])) := ⟨quartic_irreducible⟩
    let e := AdjoinRoot.liftAlgHom (quartic : ℚ[X]) (Algebra.ofId ℚ (AdjoinRoot r)) (α^2) hβ
    have hfq : Module.finrank ℚ (AdjoinRoot (quartic : ℚ[X])) = 4 :=
      finrank_quotient_span_eq_natDegree.trans h₄
    have heq : Module.finrank ℚ (AdjoinRoot (quartic : ℚ[X])) =
        Module.finrank ℚ (AdjoinRoot r) := by rw [hfq, hf, he]
    let _hfin : FiniteDimensional ℚ (AdjoinRoot r) := Module.finite_of_finrank_pos (hf.symm ▸ hp)
    let _hfinq : FiniteDimensional ℚ (AdjoinRoot (quartic : ℚ[X])) :=
      Module.finite_of_finrank_pos (by rw [hfq]; decide)
    have hsur : Function.Surjective e :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
        (f := e.toLinearMap)).mp e.injective
    let eqv := AlgEquiv.ofBijective e ⟨e.injective, hsur⟩
    obtain ⟨x, hx⟩ := quartic_real_root
    let toReal := (AdjoinRoot.liftAlgHom (quartic : ℚ[X]) (Algebra.ofId ℚ ℝ) x hx).comp eqv.symm.toAlgHom
    apply octic_no_real_root (toReal α)
    rw [aeval_algHom_apply, hα, map_zero]
  · exact (associated_of_dvd_of_natDegree_le hd ho0 (by omega)).irreducible hr

end
end MO404462Q1

end

section

/-!
Finite polynomial identities used in the proposed Frobenius calculation.

The identities are first proved over `ℤ[X]`, where `ring` can normalize all
coefficients.  We then map them to `ZMod 2` or `ZMod 3`; the error terms vanish
because the characteristic divides their scalar coefficients.  This avoids
relying on computational reduction of `ZMod` numerals (which is noncomputable
in the quotient presentation used by Mathlib).

Applying these identities to prime ideals of the target requires the corresponding local order to be maximal.
-/

open Polynomial

namespace Mo404462.FiniteSplitting

noncomputable def hInt : ℤ[X] :=
  X^8 + 9 * X^6 + 23 * X^4 + 14 * X^2 + 1

noncomputable def gInt : ℤ[X] :=
  X^8 - 4 * X^7 + 16 * X^6 - 34 * X^5 + 54 * X^4 -
    56 * X^3 + 36 * X^2 - 13 * X + 2

private noncomputable def hThreeRhsInt : ℤ[X] :=
  (X - 1) * (X + 1) *
    (X^3 - X^2 + X + 1) * (X^3 + X^2 + X - 1)

private noncomputable def gTwoRhsInt : ℤ[X] :=
  X * (X + 1) * (X^3 + X + 1) * (X^3 + X^2 + 1)

private noncomputable def hTwoRhsInt : ℤ[X] := X^8 + X^6 + X^4 + 1

private theorem h_int_three_identity :
    hInt = hThreeRhsInt + 9 * X^6 + 21 * X^4 + 18 * X^2 := by
  dsimp [hInt, hThreeRhsInt]
  ring

private theorem g_int_two_identity :
    gInt = gTwoRhsInt - 6 * X^7 + 14 * X^6 - 38 * X^5 +
      50 * X^4 - 58 * X^3 + 34 * X^2 - 14 * X + 2 := by
  dsimp [gInt, gTwoRhsInt]
  ring

private theorem h_int_two_identity :
    hInt = hTwoRhsInt + 8 * X^6 + 22 * X^4 + 14 * X^2 := by
  dsimp [hInt, hTwoRhsInt]
  ring

noncomputable def hMod2 : Polynomial (ZMod 2) :=
  Polynomial.map (Int.castRingHom (ZMod 2)) hInt

noncomputable def hMod3 : Polynomial (ZMod 3) :=
  Polynomial.map (Int.castRingHom (ZMod 3)) hInt

noncomputable def gMod2 : Polynomial (ZMod 2) :=
  Polynomial.map (Int.castRingHom (ZMod 2)) gInt

private theorem cast9_mod3 : (9 : ZMod 3) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 9 0 3).2 (by norm_num)

private theorem cast21_mod3 : (21 : ZMod 3) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 21 0 3).2 (by norm_num)

private theorem cast18_mod3 : (18 : ZMod 3) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 18 0 3).2 (by norm_num)

private theorem cast6_mod2 : (6 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 6 0 2).2 (by norm_num)

private theorem cast14_mod2 : (14 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 14 0 2).2 (by norm_num)

private theorem cast38_mod2 : (38 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 38 0 2).2 (by norm_num)

private theorem cast50_mod2 : (50 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 50 0 2).2 (by norm_num)

private theorem cast58_mod2 : (58 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 58 0 2).2 (by norm_num)

private theorem cast34_mod2 : (34 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 34 0 2).2 (by norm_num)

private theorem cast8_mod2 : (8 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 8 0 2).2 (by norm_num)

private theorem cast22_mod2 : (22 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 22 0 2).2 (by norm_num)

private theorem cast2_mod2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2

/-- A natural-number coefficient that vanishes in `R` also vanishes as a
polynomial constant.  Writing this lemma at the polynomial level is important:
` simp` does not automatically expose an `OfNat` polynomial as `C n`. -/
private theorem polynomial_natCast_eq_zero {R : Type*} [Semiring R]
    (n : ℕ) (hn : (n : R) = 0) : (n : Polynomial R) = 0 := by
  rw [show (n : Polynomial R) = Polynomial.C (n : R) by
    simp]
  simp [hn]

theorem h_mod_three_factorization :
    hMod3 = (X - 1) * (X + 1) *
      (X^3 - X^2 + X + 1) * (X^3 + X^2 + X - 1) := by
  change Polynomial.map (Int.castRingHom (ZMod 3)) hInt = _
  rw [h_int_three_identity]
  have h9 : (9 : Polynomial (ZMod 3)) = 0 :=
    polynomial_natCast_eq_zero 9 cast9_mod3
  have h21 : (21 : Polynomial (ZMod 3)) = 0 :=
    polynomial_natCast_eq_zero 21 cast21_mod3
  have h18 : (18 : Polynomial (ZMod 3)) = 0 :=
    polynomial_natCast_eq_zero 18 cast18_mod3
  simp [hThreeRhsInt, h9, h21, h18]

theorem g_mod_two_factorization :
    gMod2 = X * (X + 1) * (X^3 + X + 1) * (X^3 + X^2 + 1) := by
  change Polynomial.map (Int.castRingHom (ZMod 2)) gInt = _
  rw [g_int_two_identity]
  have h6 : (6 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 6 cast6_mod2
  have h14 : (14 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 14 cast14_mod2
  have h38 : (38 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 38 cast38_mod2
  have h50 : (50 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 50 cast50_mod2
  have h58 : (58 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 58 cast58_mod2
  have h34 : (34 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 34 cast34_mod2
  have h2 : (2 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 2 cast2_mod2
  simp [gTwoRhsInt, h6, h14, h38, 
    h50, h58, h34, h2]

/-- The reduction of the octic polynomial modulo 2 is not used directly,
    because the index of its power basis is divisible by 2. -/
theorem h_mod_two_reduction :
    hMod2 = X^8 + X^6 + X^4 + 1 := by
  change Polynomial.map (Int.castRingHom (ZMod 2)) hInt = _
  rw [h_int_two_identity]
  have h8 : (8 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 8 cast8_mod2
  have h22 : (22 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 22 cast22_mod2
  have h14 : (14 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 14 cast14_mod2
  simp [hTwoRhsInt, h8, h22, h14]

/-- The cubic subfield stays inert in the modular calculation at 3. -/
theorem c_mod_three_irreducible : Irreducible (MO404462Q1.cubic : (ZMod 3)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (MO404462Q1.cubic : (ZMod 3)[X]).natDegree = 3 := by
      unfold MO404462Q1.cubic
      compute_degree!
    simp [hd]
  · intro x
    unfold IsRoot MO404462Q1.cubic
    rw [eval_sub, eval_sub, eval_sub, eval_mul, eval_mul, eval_pow, eval_pow, eval_X,
      eval_one, eval_ofNat, eval_ofNat]
    fin_cases x <;> decide

theorem gMod2_dvd_X_pow_sub_X : gMod2 ∣ X ^ 8 - X := by
  have h : gTwoRhsInt = X ^ 8 - X + 2 * (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 +
      X ^ 3 + X ^ 2 + X) := by
    unfold gTwoRhsInt
    ring
  have hz : (2 : (ZMod 2)[X]) = 0 := polynomial_natCast_eq_zero 2 cast2_mod2
  have he := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) h
  simp [gTwoRhsInt, hz] at he
  rw [g_mod_two_factorization, he]

theorem hMod3_dvd_X_pow_sub_X : hMod3 ∣ X ^ 27 - X := by
  let q : ℤ[X] := X^19 + X^15 + X^13 + 2*X^9 + X^5 + 2*X^3 + 2*X
  have h : hThreeRhsInt * q = X ^ 27 - X + 3 * (X ^ 23 - X ^ 21 + X ^ 19 -
      X ^ 15 + 2 * X ^ 13 - 2 * X ^ 11 + 2 * X ^ 9 - X ^ 5 - 2 * X ^ 3 + X) := by
    unfold hThreeRhsInt q
    ring
  have hz : (3 : (ZMod 3)[X]) = 0 := polynomial_natCast_eq_zero 3 (ZMod.natCast_self 3)
  have he := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) h
  simp [hThreeRhsInt, hz] at he
  rw [h_mod_three_factorization]
  exact ⟨_, he.symm⟩

end Mo404462.FiniteSplitting

end

section

/-! Rational inclusion witnesses for the two subfields of the target. The
identities are checked by exact arithmetic in Lean. -/

namespace MO404462Q1

open Polynomial PolynomialCertificate

def targetCoefficients : List ℚ :=
  [635017424896, -807251576832, 330701977600, 28607489536, -31439415040, 139822208,
    4205123840, -3179566016, 1254448448, 228783352, -138065100, -13364304, 5199537,
    1352722, 423527, -41425, 4678, -5192, 2434, 1579, 81, -43, -2, 3, 1]

def cubicCoefficients : List ℚ := [-1, -14, -11, 1]

def octicCoefficients : List ℚ := [1, 0, 14, 0, 23, 0, 9, 0, 1]

theorem polynomial_targetCoefficients :
    polynomial targetCoefficients = OMA.S_mo_404462.definingPolynomial := by
  simp only [targetCoefficients, polynomial, OMA.S_mo_404462.definingPolynomial,
    map_ofNat, map_one, map_neg]
  ring

private def cubicInclusion : List ℚ :=
  [(1948401365195649045074617460856301921641896779430582786877299947 : ℚ) / 237830016490697521001268464083061483936943434331813045114042258,
    (11618776150344883657626553291785475362766599562781509753519646485 : ℚ) / 1902640131925580168010147712664491871495547474654504360912338064,
    (-2375185693304434483664173211917371304756721207123476282897474951 : ℚ) / 1268426754617053445340098475109661247663698316436336240608225376,
    (-1681316433559149580737992504002233739574053527585379791443466227 : ℚ) / 2536853509234106890680196950219322495327396632872672481216450752,
    (3954792698965169252938374102290837406848068524059580880667850187 : ℚ) / 15221121055404641344081181701315934971964379797236034887298704512,
    (1158261797010615509707735756865209401221050565192126045603082045 : ℚ) / 10147414036936427562720787800877289981309586531490689924865803008,
    (628103138210106112923477974568022029862927864263919641404672939 : ℚ) / 60884484221618565376324726805263739887857519188944139549194818048,
    (321647268801940505135695817916900049995671976483549636720993273 : ℚ) / 10147414036936427562720787800877289981309586531490689924865803008,
    (-127575885673891067435352185886544820911732731486406143933782365 : ℚ) / 20294828073872855125441575601754579962619173062981379849731606016,
    (-690947122417653824664642427242240274131728861754171424008805033 : ℚ) / 162358624590982841003532604814036639700953384503851038797852848128,
    (449423108219835764292347744986503984118029920671170461731375831 : ℚ) / 974151747545897046021195628884219838205720307023106232787117088768,
    (22253825139875853663421644439986856065414862971242590886275157 : ℚ) / 60884484221618565376324726805263739887857519188944139549194818048,
    (72303529193933849451793462261337717336178550001883566624269351 : ℚ) / 974151747545897046021195628884219838205720307023106232787117088768,
    (3123763618692301222120990511296352371054956782772929857534175 : ℚ) / 324717249181965682007065209628073279401906769007702077595705696256,
    (-348707666535880190901547986285589856477394984961720450114195 : ℚ) / 487075873772948523010597814442109919102860153511553116393558544384,
    (81242444815970703023704911934777551821958688709487017409415 : ℚ) / 121768968443237130752649453610527479775715038377888279098389636096,
    (47124129597686586527349204361513018444666807801588512266339 : ℚ) / 121768968443237130752649453610527479775715038377888279098389636096,
    (225286730911034481384007863941034651405507398856872522292835 : ℚ) / 974151747545897046021195628884219838205720307023106232787117088768,
    (16578009421873358286159967319356672858593250631796158188363 : ℚ) / 324717249181965682007065209628073279401906769007702077595705696256,
    (-653626832322282333485364497073897818143443103208065938077 : ℚ) / 974151747545897046021195628884219838205720307023106232787117088768,
    (-165740898642144550389228232911765485495041786204003896775 : ℚ) / 243537936886474261505298907221054959551430076755776558196779272192,
    (136773385468738685293524017078004112227562423289717995453 : ℚ) / 324717249181965682007065209628073279401906769007702077595705696256,
    (189367880308123943517330685174216147982154608852635086143 : ℚ) / 974151747545897046021195628884219838205720307023106232787117088768,
    (3990837797421487920036903379242424123879062975272901977 : ℚ) / 121768968443237130752649453610527479775715038377888279098389636096]

private def octicInclusion : List ℚ :=
  [(-3016993654128197933991140684759014912700071244818468449568628278858669441351883713623572182631311698253915679 : ℚ) / 4394986414825987170668947280668954739373860471695803459399677406437685916034984129410716427256607552169508104,
    (2088869868185770968102094327516473314994919127955324470391968053711113445724159893066586315012717190120504855 : ℚ) / 4394986414825987170668947280668954739373860471695803459399677406437685916034984129410716427256607552169508104,
    (1402366749319728659918796712115999662766303896991466852688192109406052644730998085174060635123094770821574593 : ℚ) / 8789972829651974341337894561337909478747720943391606918799354812875371832069968258821432854513215104339016208,
    (81422013506417951793452975950703233001312155344827144196187221877194785900425995897438854427875277172164437 : ℚ) / 8789972829651974341337894561337909478747720943391606918799354812875371832069968258821432854513215104339016208,
    (3912872542876835105819059376840254118424300289701621732500145887115089226696391362547225529003672705770005197 : ℚ) / 105479673955823692096054734736054913744972651320699283025592257754504461984839619105857194254158581252068194496,
    (-235963535768144164702959143997889751628960520943221671905562764112458065009656676861936770109467788749991647 : ℚ) / 52739836977911846048027367368027456872486325660349641512796128877252230992419809552928597127079290626034097248,
    (-993745954342764304790496136239387580363289393214309026195460934710973245476919805100787256598422466962985617 : ℚ) / 281279130548863178922812625962813103319927070188531421401579354012011898626238984282285851344422883338848518656,
    (440533207762587645970454627528778976511481451669009328193423511862684127491954490491012547932390390881427757 : ℚ) / 140639565274431589461406312981406551659963535094265710700789677006005949313119492141142925672211441669424259328,
    (546663076177220498080737089123594984498324551216720428796973631555600894239089545228466437531492372258950087 : ℚ) / 3375349566586358147073751511553757239839124842262377056818952248144142783514867811387430216133074600066182223872,
    (-722042784561813375714525171386477533146483350355485987693693133814869138772979150570874919111605209815473709 : ℚ) / 3375349566586358147073751511553757239839124842262377056818952248144142783514867811387430216133074600066182223872,
    (245852265803220842222652556429240543462397912200704281415571491462890209513672237493987785160610500164044257 : ℚ) / 13501398266345432588295006046215028959356499369049508227275808992576571134059471245549720864532298400264728895488,
    (38366306956849608435812208445747354972487136878705402720535984177762997165095451114961962116995670015651227 : ℚ) / 2250233044390905431382501007702504826559416561508251371212634832096095189009911874258286810755383066710788149248,
    (64795199924113290028369068736195559285790998646014851920535836809942522694819816967931270680389833143382339 : ℚ) / 13501398266345432588295006046215028959356499369049508227275808992576571134059471245549720864532298400264728895488,
    (14572426971276327520154723553954409215062950288191437604649652481539286541606413947428608077971195827674147 : ℚ) / 13501398266345432588295006046215028959356499369049508227275808992576571134059471245549720864532298400264728895488,
    (333896231224741072263548708155044385924327609438330640195633617688843885537364031237175375865470546839579 : ℚ) / 2250233044390905431382501007702504826559416561508251371212634832096095189009911874258286810755383066710788149248,
    (84927396436185336741890272640447813395348934636278704831277520885254449929705117440777700225286901302265 : ℚ) / 1687674783293179073536875755776878619919562421131188528409476124072071391757433905693715108066537300033091111936,
    (19261250625764736086269259715210264319411349253611977442156861724978926653026409881548805874575463627221 : ℚ) / 2250233044390905431382501007702504826559416561508251371212634832096095189009911874258286810755383066710788149248,
    (154432711211410588648909083239579363920039454886605121483157282169041488388903878863860929483585226907879 : ℚ) / 13501398266345432588295006046215028959356499369049508227275808992576571134059471245549720864532298400264728895488,
    (49098388319291480956150091987415777259294722361580581062564060920004363641145446888066227767027134089609 : ℚ) / 13501398266345432588295006046215028959356499369049508227275808992576571134059471245549720864532298400264728895488,
    (1967123947955700603308535065623390726000408042363150477486057045167864630103268582441594970001798402945 : ℚ) / 13501398266345432588295006046215028959356499369049508227275808992576571134059471245549720864532298400264728895488,
    (-282424182541450436152389332872120498874916477373333526515439575539211550658574270048045651933781380441 : ℚ) / 6750699133172716294147503023107514479678249684524754113637904496288285567029735622774860432266149200132364447744,
    (68303029851255361448632144200912742880444346428433774259600625440005087925752777296321036395242427405 : ℚ) / 4500466088781810862765002015405009653118833123016502742425269664192190378019823748516573621510766133421576298496,
    (139575126968686062893433849182504735292897591986932816496108743020147139018767708123585347642975456893 : ℚ) / 13501398266345432588295006046215028959356499369049508227275808992576571134059471245549720864532298400264728895488,
    (6599043608147362564885508508481746614962910453221011675124636211152024651283356764991445916343832639 : ℚ) / 3375349566586358147073751511553757239839124842262377056818952248144142783514867811387430216133074600066182223872]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem cubic_inclusion_check :
    composeMod targetCoefficients cubicCoefficients cubicInclusion = [] := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem octic_inclusion_check :
    composeMod targetCoefficients octicCoefficients octicInclusion = [] := by decide +kernel

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem cubic_root_of_target_root {x : A}
    (hx : aeval x OMA.S_mo_404462.definingPolynomial = 0) :
    ∃ y : A, aeval y (polynomial cubicCoefficients) = 0 :=
  ⟨_, zero_of_composeMod cubic_inclusion_check (polynomial_targetCoefficients.symm ▸ hx)⟩

theorem octic_root_of_target_root {x : A}
    (hx : aeval x OMA.S_mo_404462.definingPolynomial = 0) :
    ∃ y : A, aeval y (polynomial octicCoefficients) = 0 :=
  ⟨_, zero_of_composeMod octic_inclusion_check (polynomial_targetCoefficients.symm ▸ hx)⟩

end MO404462Q1

end

section

/-! The two integral generators of the octic field used at 2 and 3. -/

open Polynomial MO404462Q1.PolynomialCertificate
open Mo404462.FiniteSplitting

namespace MO404462Q1

noncomputable section

def gCoefficients : List ℚ := [2, -13, 36, -56, 54, -34, 16, -4, 1]

private def gInH : List ℚ := [1/2, 1, 0, 8, 0, 4, 0, 1/2]

private def hInG : List ℚ := [-1/3, -4, 17, -65/3, 50/3, -9, 7/3, -2/3]

theorem octicInt_map_rat : hInt.map (Int.castRingHom ℚ) = octic := by
  simp [hInt, octic]

private theorem polynomial_octic : polynomial octicCoefficients = (octic : ℚ[X]) := by
  simp only [octicCoefficients, polynomial, octic, map_zero, map_one, map_ofNat]
  ring

theorem polynomial_g : polynomial gCoefficients = gInt.map (Int.castRingHom ℚ) := by
  simp only [gCoefficients, polynomial, gInt, map_one, map_ofNat, map_neg,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  ring

theorem gInt_monic : gInt.Monic := by unfold gInt; monicity!

theorem hInt_monic : hInt.Monic := by unfold hInt; monicity!

theorem gInt_natDegree : gInt.natDegree = 8 := by unfold gInt; compute_degree!

theorem hInt_natDegree : hInt.natDegree = 8 := by unfold hInt; compute_degree!

theorem g_root_of_octic_root {A : Type*} [CommRing A] [Algebra ℚ A] {x : A}
    (hx : aeval x (octic : ℚ[X]) = 0) :
    ∃ y : A, aeval y (gInt.map (Int.castRingHom ℚ)) = 0 := by
  refine ⟨aeval x (polynomial gInH), ?_⟩
  rw [← polynomial_g]
  exact zero_of_composeMod (by decide +kernel : composeMod octicCoefficients gCoefficients gInH = [])
    (polynomial_octic.symm ▸ hx)

theorem g_rat_irreducible : Irreducible (gInt.map (Int.castRingHom ℚ)) := by
  let g := gInt.map (Int.castRingHom ℚ)
  have hg : g.Monic := gInt_monic.map _
  have hd : g.natDegree = 8 := (gInt_monic.natDegree_map _).trans gInt_natDegree
  obtain ⟨r, hr, hdiv⟩ := exists_irreducible_of_natDegree_pos
    (show 0 < g.natDegree by rw [hd]; decide)
  let : Fact (Irreducible r) := ⟨hr⟩
  have hx : aeval (AdjoinRoot.root r) (polynomial gCoefficients) = 0 :=
    polynomial_g.symm ▸ aeval_adjoinRoot_of_dvd hdiv
  have hy := zero_of_composeMod
    (by decide +kernel : composeMod gCoefficients octicCoefficients hInG = []) hx
  rw [polynomial_octic] at hy
  have h₈ : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have hfin : Module.finrank ℚ (AdjoinRoot r) = r.natDegree :=
    finrank_quotient_span_eq_natDegree
  have hdiv₈ := degree_dvd_of_root octic_irreducible hy
  rw [h₈, hfin] at hdiv₈
  have hle := Nat.le_of_dvd hr.natDegree_pos hdiv₈
  exact (associated_of_dvd_of_natDegree_le hdiv hg.ne_zero (hd.trans_le hle)).irreducible hr

end

end MO404462Q1

end

section

/-! Irreducibility and the archimedean signature of the target field. -/

open Polynomial OMA.S_mo_404462 NumberField NumberField.InfinitePlace

namespace MO404462Q1

noncomputable section

theorem definingPolynomial_natDegree : definingPolynomial.natDegree = 24 := by
  unfold definingPolynomial
  compute_degree!

theorem polynomial_cubicCoefficients :
    PolynomialCertificate.polynomial cubicCoefficients = (cubic : ℚ[X]) := by
  simp only [PolynomialCertificate.polynomial, cubicCoefficients, cubic, map_neg, map_one,
    map_ofNat]
  ring

theorem polynomial_octicCoefficients :
    PolynomialCertificate.polynomial octicCoefficients = (octic : ℚ[X]) := by
  simp only [PolynomialCertificate.polynomial, octicCoefficients, octic, map_zero, map_one,
    map_ofNat]
  ring

theorem definingPolynomial_irreducible : Irreducible definingPolynomial := by
  have hf0 : definingPolynomial ≠ 0 := by
    intro h
    have hd := definingPolynomial_natDegree
    simp [h] at hd
  obtain ⟨r, hr, hd⟩ := exists_irreducible_of_natDegree_pos
    (show 0 < definingPolynomial.natDegree by rw [definingPolynomial_natDegree]; decide)
  let : Fact (Irreducible r) := ⟨hr⟩
  have hα : aeval (AdjoinRoot.root r) definingPolynomial = 0 := by
    exact aeval_adjoinRoot_of_dvd hd
  obtain ⟨x, hx⟩ := cubic_root_of_target_root hα
  obtain ⟨y, hy⟩ := octic_root_of_target_root hα
  rw [polynomial_cubicCoefficients] at hx
  rw [polynomial_octicCoefficients] at hy
  have h₃ : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!
  have h₈ : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have hfin : Module.finrank ℚ (AdjoinRoot r) = r.natDegree :=
    finrank_quotient_span_eq_natDegree
  have hd₃ := degree_dvd_of_root cubic_irreducible hx
  have hd₈ := degree_dvd_of_root octic_irreducible hy
  rw [h₃, hfin] at hd₃
  rw [h₈, hfin] at hd₈
  have h24 : 24 ∣ r.natDegree := (show Nat.Coprime 3 8 by decide).mul_dvd_of_dvd_of_dvd hd₃ hd₈
  have hge := Nat.le_of_dvd hr.natDegree_pos h24
  exact (associated_of_dvd_of_natDegree_le hd hf0
    (by rwa [definingPolynomial_natDegree])).irreducible hr

theorem definingPolynomial_no_real_root (x : ℝ) : aeval x definingPolynomial ≠ 0 := by
  intro hx
  obtain ⟨y, hy⟩ := octic_root_of_target_root hx
  rw [polynomial_octicCoefficients] at hy
  exact octic_no_real_root y hy

/-- The target field is totally imaginary with twelve complex places. -/
theorem definingPolynomial_signature (hirr : Irreducible definingPolynomial) :
    letI : Fact (Irreducible definingPolynomial) := ⟨hirr⟩
    nrRealPlaces (AdjoinRoot definingPolynomial) = 0 ∧
      nrComplexPlaces (AdjoinRoot definingPolynomial) = 12 := by
  let : Fact (Irreducible definingPolynomial) := ⟨hirr⟩
  let K := AdjoinRoot definingPolynomial
  change nrRealPlaces K = 0 ∧ nrComplexPlaces K = 12
  have hr : nrRealPlaces K = 0 := by
    classical
    rw [← card_real_embeddings, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨φ, hφ⟩ => ?_⟩
    let e := hφ.embedding.toRatAlgHom
    let x : K := AdjoinRoot.root definingPolynomial
    have hx : aeval x definingPolynomial = 0 := aeval_adjoinRoot_of_dvd dvd_rfl
    exact definingPolynomial_no_real_root (e x) (by rw [aeval_algHom_apply, hx, map_zero])
  refine ⟨hr, ?_⟩
  have hfin : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  have hcard := card_add_two_mul_card_eq_rank K
  omega

end
end MO404462Q1

end

section

/-! Exact polynomial discriminants for the four power bases in the
discriminant comparison. -/

namespace MO404462Q1

open Polynomial PolynomialCertificate OMA.S_mo_404462 Mo404462.FiniteSplitting

private def derivativeFrom : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, a :: as => ((k : ℚ) * a) :: derivativeFrom (k + 1) as

private def derivativeCoeffs (v : List ℚ) : List ℚ := derivativeFrom 1 v.tail

private theorem coeff_derivativeFrom (k n : ℕ) (v : List ℚ) :
    (polynomial (derivativeFrom k v)).coeff n = v[n]?.getD 0 * ((k+n : ℕ) : ℚ) := by
  induction v generalizing k n with
  | nil => simp [derivativeFrom, polynomial]
  | cons a as ih =>
    cases n with
    | zero => simp [derivativeFrom, polynomial, mul_comm]
    | succ n =>
      simp only [derivativeFrom, polynomial, coeff_add, coeff_C, Nat.succ_ne_zero,
        ↓reduceIte, coeff_X_mul, zero_add, ih, List.getElem?_cons_succ]
      push_cast
      ring

private theorem polynomial_derivativeCoeffs (v : List ℚ) :
    polynomial (derivativeCoeffs v) = (polynomial v).derivative := by
  ext n
  simp only [derivativeCoeffs, coeff_derivativeFrom, coeff_derivative]
  rw [polynomial_coeff]
  have ht : v.tail[n]?.getD 0 = v[n+1]?.getD 0 := by cases v <;> rfl
  rw [ht]
  push_cast
  ring

private theorem signed_discr_of_resultant (fuel : ℕ) (v : List ℚ) (a : ℚ)
    (hm : (polynomial v).Monic) (hp : 0 < (polynomial v).natDegree)
    (h : resultantCoeffs fuel v (derivativeCoeffs v) = some a) :
    (-1) ^ ((polynomial v).natDegree * ((polynomial v).natDegree - 1) / 2) *
      (polynomial v).discr = a := by
  have he := resultantCoeffs_spec _ _ _ _ h
  rw [polynomial_derivativeCoeffs, natDegree_derivative, resultant_deriv
    (natDegree_pos_iff_degree_pos.mp hp), hm.leadingCoeff, mul_one] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem discr_targetPolynomial :
    definingPolynomial.discr = (primitiveOrderDiscriminant : ℚ) := by
  have hm : definingPolynomial.Monic := by unfold definingPolynomial; monicity!
  have he := signed_discr_of_resultant 26 targetCoefficients (primitiveOrderDiscriminant : ℚ)
    (polynomial_targetCoefficients.symm ▸ hm)
    (by rw [polynomial_targetCoefficients, definingPolynomial_natDegree]; decide)
    (by decide +kernel)
  rw [polynomial_targetCoefficients, definingPolynomial_natDegree] at he
  norm_num at he
  exact he

theorem discr_cubicPolynomial : (cubic : ℚ[X]).discr = 163^2 := by
  have hm : (cubic : ℚ[X]).Monic := by unfold cubic; monicity!
  have hd : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!
  have he := signed_discr_of_resultant 5 cubicCoefficients (-(163^2) : ℚ)
    (polynomial_cubicCoefficients.symm ▸ hm)
    (by rw [polynomial_cubicCoefficients, hd]; decide)
    (by decide +kernel)
  rw [polynomial_cubicCoefficients, hd] at he
  norm_num at he
  exact he

set_option maxRecDepth 3000 in
theorem discr_octicPolynomial : (octic : ℚ[X]).discr = 2^8 * 163^4 := by
  have hm : (octic : ℚ[X]).Monic := by unfold octic; monicity!
  have hd : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have he := signed_discr_of_resultant 10 octicCoefficients (2^8 * 163^4 : ℚ)
    (polynomial_octicCoefficients.symm ▸ hm)
    (by rw [polynomial_octicCoefficients, hd]; decide)
    (by decide +kernel)
  rw [polynomial_octicCoefficients, hd] at he
  norm_num at he ⊢
  exact he

set_option maxRecDepth 3000 in
theorem discr_gPolynomial : (gInt.map (Int.castRingHom ℚ)).discr = 3^2 * 163^4 := by
  have hm := gInt_monic.map (Int.castRingHom ℚ)
  have hd := (gInt_monic.natDegree_map (Int.castRingHom ℚ)).trans gInt_natDegree
  have he := signed_discr_of_resultant 10 gCoefficients (3^2 * 163^4 : ℚ)
    (polynomial_g.symm ▸ hm)
    (by rw [polynomial_g, hd]; decide)
    (by decide +kernel)
  rw [polynomial_g, hd] at he
  norm_num at he ⊢
  exact he

end MO404462Q1

end

section

/-! Relate the polynomial resultant to the integral trace form. -/

namespace MO404462Q1

open Polynomial NumberField Algebra
open scoped NumberField nonZeroDivisors

noncomputable section

theorem resultant_eq_norm_aeval {F K : Type*} [Field F] [Field K] [CharZero F]
    [Algebra F K] (pb : PowerBasis F K) (g : F[X]) :
    (minpoly F pb.gen).resultant g = Algebra.norm F (aeval pb.gen g) := by
  classical
  let : FiniteDimensional F K := pb.finite
  let p := minpoly F pb.gen
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  have hd (q : F[X]) : (q.map φ).natDegree = q.natDegree := natDegree_map _
  have hm : (p.map φ).Monic := (minpoly.monic pb.isIntegral_gen).map _
  change p.resultant g = _
  apply φ.injective
  rw [← resultant_map_map, ← hd p, ← hd g,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), hm.leadingCoeff, one_pow, one_mul]
  change _ = algebraMap F E (Algebra.norm F (aeval pb.gen g))
  rw [norm_eq_prod_embeddings F E]
  let e := PowerBasis.liftEquiv' pb (B := E)
  have hn : (p.aroots E).Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  rw [Fintype.prod_equiv e (fun σ : K →ₐ[F] E => σ (aeval pb.gen g))
    (fun x => (g.map φ).eval x.val)]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hn]
    intro x
    rfl
  · intro σ
    rw [PowerBasis.liftEquiv'_apply_coe]
    simpa only [φ, eval_map_algebraMap] using (aeval_algHom_apply σ pb.gen g).symm

theorem discr_powerBasis_eq_polynomial_discr {F K : Type*} [Field F] [Field K] [CharZero F]
    [Algebra F K] (pb : PowerBasis F K) :
    Algebra.discr F pb.basis = (minpoly F pb.gen).discr := by
  let : FiniteDimensional F K := pb.finite
  let p := minpoly F pb.gen
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hp : 0 < p.degree := (minpoly.irreducible pb.isIntegral_gen).degree_pos
  rw [Algebra.discr_powerBasis_eq_norm, ← resultant_eq_norm_aeval pb,
    natDegree_derivative, resultant_deriv hp, hm.leadingCoeff, mul_one, pb.finrank, ← pb.natDegree_minpoly]
  change (-1 : F) ^ (p.natDegree * (p.natDegree - 1) / 2) *
      ((-1 : F) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.discr) = p.discr
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem intCast_discr_integralFamily {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → 𝓞 K) :
    (Algebra.discr ℤ v : ℚ) =
      Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (v i)) := by
  classical
  have ht : (Algebra.traceMatrix ℤ v).map (algebraMap ℤ ℚ) =
      Algebra.traceMatrix ℚ (fun i => algebraMap (𝓞 K) K (v i)) := by
    ext i j
    simp only [Matrix.map_apply, traceMatrix_apply, traceForm_apply, ← map_mul]
    exact (Algebra.trace_localization ℤ ℤ⁰ (v i * v j)).symm
  rw [Algebra.discr_def, Algebra.discr_def, ← ht]
  exact RingHom.map_det (algebraMap ℤ ℚ) _

end
end MO404462Q1

end

section

/-! The discriminant of a product basis is the determinant of the
Kronecker product of the two trace matrices. -/

namespace MO404462Q1

open Algebra TensorProduct Matrix
open scoped TensorProduct Kronecker

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

theorem trace_tmul [Module.Free R A] [Module.Free R B] [Module.Finite R A]
    [Module.Finite R B] (x : A) (y : B) :
    Algebra.trace R (A ⊗[R] B) (x ⊗ₜ y) = Algebra.trace R A x * Algebra.trace R B y := by
  rw [Algebra.trace_apply, Algebra.trace_apply, Algebra.trace_apply]
  have hh : Algebra.lmul R (A ⊗[R] B) (x ⊗ₜ y) =
      TensorProduct.map (Algebra.lmul R A x) (Algebra.lmul R B y) := by
    ext a b
    simp [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hh, LinearMap.trace_tensorProduct']

theorem discr_tensorProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (a : Module.Basis ι R A) (b : Module.Basis κ R B) :
    Algebra.discr R (a.tensorProduct b) =
      Algebra.discr R a ^ Fintype.card κ * Algebra.discr R b ^ Fintype.card ι := by
  let : Module.Free R A := Module.Free.of_basis a
  let : Module.Free R B := Module.Free.of_basis b
  let : Module.Finite R A := Module.Finite.of_basis a
  let : Module.Finite R B := Module.Finite.of_basis b
  have he : Algebra.traceMatrix R (a.tensorProduct b) =
      Algebra.traceMatrix R a ⊗ₖ Algebra.traceMatrix R b := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.TensorProduct.tmul_mul_tmul, trace_tmul]
  rw [Algebra.discr_def, he, det_kronecker, ← Algebra.discr_def, ← Algebra.discr_def]

end MO404462Q1

end

section

/-! A pair of roots of coprime degrees gives a product basis in the compositum. -/

namespace MO404462Q1

open Polynomial Algebra TensorProduct
open scoped TensorProduct

noncomputable section

abbrev rootLift {L : Type*} [CommRing L] [Algebra ℚ L]
    (f : ℚ[X]) (a : L) (ha : aeval a f = 0) :
    AdjoinRoot f →ₐ[ℚ] L :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ L) a ha

/-- The multiplication map for subfields generated by roots of coprime
degrees, when the ambient field has exactly the product degree. -/
def tensorEquivOfRoots {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {f g : ℚ[X]} [hf : Fact (Irreducible f)] [hg : Fact (Irreducible g)]
    {x y : K} (hx : aeval x f = 0) (hy : aeval y g = 0)
    (hcop : Nat.Coprime f.natDegree g.natDegree)
    (hd : Module.finrank ℚ K = f.natDegree * g.natDegree) :
    AdjoinRoot f ⊗[ℚ] AdjoinRoot g ≃ₐ[ℚ] K := by
  let ψ : AdjoinRoot f ⊗[ℚ] AdjoinRoot g →ₐ[ℚ] K :=
    Algebra.TensorProduct.lift (rootLift f x hx) (rootLift g y hy) (fun _ _ => Commute.all ..)
  have hfree : Module.finrank ℚ (AdjoinRoot f) = f.natDegree :=
    finrank_quotient_span_eq_natDegree
  have hfree' : Module.finrank ℚ (AdjoinRoot g) = g.natDegree :=
    finrank_quotient_span_eq_natDegree
  let : FiniteDimensional ℚ (AdjoinRoot f) :=
    Module.finite_of_finrank_pos (hfree ▸ hf.out.natDegree_pos)
  let : FiniteDimensional ℚ (AdjoinRoot g) :=
    Module.finite_of_finrank_pos (hfree' ▸ hg.out.natDegree_pos)
  let E := Algebra.IsAlgebraic.toIntermediateField ψ.range
  letI : Algebra ℚ E := E.algebra'
  have hxE : x ∈ E := by
    change x ∈ ψ.range
    refine ⟨AdjoinRoot.root f ⊗ₜ (1 : AdjoinRoot g), ?_⟩
    change rootLift f x hx (AdjoinRoot.root f) * rootLift g y hy 1 = x
    rw [map_one, mul_one]
    exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) x hx
  have hyE : y ∈ E := by
    change y ∈ ψ.range
    refine ⟨(1 : AdjoinRoot f) ⊗ₜ AdjoinRoot.root g, ?_⟩
    change rootLift f x hx 1 * rootLift g y hy (AdjoinRoot.root g) = y
    rw [map_one, one_mul]
    exact AdjoinRoot.liftAlgHom_root g (Algebra.ofId ℚ K) y hy
  let x' : E := ⟨x, hxE⟩
  let y' : E := ⟨y, hyE⟩
  have hxf : aeval x' f = 0 := by
    apply E.val.injective
    change E.val (aeval x' f) = E.val 0
    rw [← aeval_algHom_apply E.val, map_zero]
    exact hx
  have hyg : aeval y' g = 0 := by
    apply E.val.injective
    change E.val (aeval y' g) = E.val 0
    rw [← aeval_algHom_apply E.val, map_zero]
    exact hy
  have hm := hcop.mul_dvd_of_dvd_of_dvd (degree_dvd_of_root hf.out hxf)
    (degree_dvd_of_root hg.out hyg)
  have hle : Module.finrank ℚ E ≤ Module.finrank ℚ K :=
    Submodule.finrank_le E.toSubmodule
  have hEq : Module.finrank ℚ E = Module.finrank ℚ K :=
    hle.antisymm (hd ▸ Nat.le_of_dvd Module.finrank_pos hm)
  have htop : ψ.toLinearMap.range = ⊤ := Submodule.eq_top_of_finrank_eq hEq
  have hsur : Function.Surjective ψ := LinearMap.range_eq_top.mp htop
  have hdim : Module.finrank ℚ (AdjoinRoot f ⊗[ℚ] AdjoinRoot g) = Module.finrank ℚ K := by
    rw [Module.finrank_tensorProduct, hfree, hfree', hd]
  exact AlgEquiv.ofBijective ψ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur, hsur⟩

theorem tensorEquivOfRoots_tmul {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {f g : ℚ[X]} [Fact (Irreducible f)] [Fact (Irreducible g)]
    {x y : K} (hx : aeval x f = 0) (hy : aeval y g = 0)
    (hcop : Nat.Coprime f.natDegree g.natDegree)
    (hd : Module.finrank ℚ K = f.natDegree * g.natDegree)
    (a : AdjoinRoot f) (b : AdjoinRoot g) :
    tensorEquivOfRoots hx hy hcop hd (a ⊗ₜ b) = rootLift f x hx a * rootLift g y hy b := by
  rfl

end

end MO404462Q1

end

section

/-! Injective maps of monic orders, and the coprime-degree argument for their
rational compositum. -/

open Polynomial

namespace MO404462Q1

noncomputable section

theorem adjoinRoot_map_injective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) {p : A[X]} (hm : p.Monic) :
    Function.Injective (AdjoinRoot.map f p (p.map f) dvd_rfl) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  have hmapped : AdjoinRoot.map f p (p.map f) dvd_rfl (AdjoinRoot.mk p q) =
      AdjoinRoot.mk (p.map f) (q.map f) := by
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  rw [hmapped, AdjoinRoot.mk_eq_zero] at ha
  exact AdjoinRoot.mk_eq_zero.mpr ((map_dvd_map f hf hm).mp ha)

/-- An irreducible polynomial over the rationals stays irreducible over an
extension whose degree is coprime to its degree. -/
theorem irreducible_map_rat_of_coprime {F : Type*} [Field F] [Algebra ℚ F] {f : ℚ[X]}
    (hf : Irreducible f) (hc : Nat.Coprime f.natDegree (Module.finrank ℚ F)) :
    Irreducible (f.map (algebraMap ℚ F)) := by
  let h := f.map (algebraMap ℚ F)
  have hd : h.natDegree = f.natDegree := natDegree_map _
  have hn : h ≠ 0 := map_ne_zero hf.ne_zero
  obtain ⟨r, hr, hdiv⟩ :=
    exists_irreducible_of_natDegree_pos (show 0 < h.natDegree from hd.symm ▸ hf.natDegree_pos)
  let : Fact (Irreducible r) := ⟨hr⟩
  let L := AdjoinRoot r
  let x : L := AdjoinRoot.root r
  have hh : aeval x h = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hdiv
  have hx : aeval x f = 0 := by
    rw [← aeval_map_algebraMap F]
    exact hh
  have hfin : Module.finrank F L = r.natDegree := finrank_quotient_span_eq_natDegree
  have ht : Module.finrank ℚ L = Module.finrank ℚ F * r.natDegree := by
    rw [← hfin, Module.finrank_mul_finrank]
  have hdv := degree_dvd_of_root hf hx
  rw [ht] at hdv
  have hle := Nat.le_of_dvd hr.natDegree_pos (hc.dvd_of_dvd_mul_left hdv)
  exact (associated_of_dvd_of_natDegree_le hdiv hn (hd.trans_le hle)).irreducible hr

end

end MO404462Q1

end

section

/-! Read the prime-ideal norms used by the certificate from a residue algebra. -/

open IsDedekindDomain
open scoped NumberField

namespace MO404462Q1

noncomputable section

theorem idealAbsNorm_eq_natCard {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    Ideal.absNorm I = Nat.card (𝓞 K ⧸ I) := by
  let : Infinite (𝓞 K) := Infinite.of_injective (algebraMap ℤ (𝓞 K))
    (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  exact (Ideal.absNorm_apply I).trans (Submodule.cardQuot_apply I)

/-- A product description of the reduction of the integer ring gives eight
distinct prime ideals, each with the order of one residue field as its norm. -/
theorem factorization_of_residue_product {K F : Type*} [Field K] [NumberField K] [Field F]
    (p : ℕ) (hp : p ≠ 0)
    (e : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → F)) :
    ∃ P : Fin 8 ↪ HeightOneSpectrum (𝓞 K),
      (∀ i, Ideal.absNorm (P i).asIdeal = Nat.card F) ∧
      (∏ i, (P i).asIdeal) = Ideal.span {(p : 𝓞 K)} := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let q : 𝓞 K →+* (Fin 8 → F) := e.toRingHom.comp (Ideal.Quotient.mk I)
  have hq : Function.Surjective q := e.surjective.comp Ideal.Quotient.mk_surjective
  let f (i : Fin 8) : 𝓞 K →+* F := (Pi.evalRingHom (fun _ : Fin 8 => F) i).comp q
  have hf (i : Fin 8) : Function.Surjective (f i) := by
    intro x
    obtain ⟨a, ha⟩ := hq (fun _ => x)
    exact ⟨a, congrFun ha i⟩
  have hp' : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmem (i : Fin 8) : (p : 𝓞 K) ∈ RingHom.ker (f i) := by
    have he : Ideal.Quotient.mk I (p : 𝓞 K) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    change ((Pi.evalRingHom (fun _ : Fin 8 => F) i).comp e.toRingHom)
      (Ideal.Quotient.mk I ↑p) = 0
    rw [he, map_zero]
  let P (i : Fin 8) : HeightOneSpectrum (𝓞 K) :=
    ⟨RingHom.ker (f i), RingHom.ker_isPrime (f i), by
      intro h
      exact hp' (by simpa only [h, Ideal.mem_bot] using hmem i)⟩
  have hi : Function.Injective P := by
    intro i j heq
    by_contra hne
    obtain ⟨a, ha⟩ := hq (fun k => if k = i then 0 else 1)
    have hai : f i a = 0 := by
      change q a i = 0
      simpa using congrFun ha i
    have haj : f j a = 1 := by
      change q a j = 1
      simpa [Ne.symm hne] using congrFun ha j
    have haP : a ∈ (P i).asIdeal := hai
    rw [heq] at haP
    exact one_ne_zero (haj.symm.trans haP)
  have hfactor : (∏ i, (P i).asIdeal) = I := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · ext a
      simp only [Ideal.mem_iInf, Finset.mem_univ, forall_const]
      change (∀ i, f i a = 0) ↔ a ∈ I
      have hzero : (∀ i, f i a = 0) ↔ q a = 0 :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      rw [hzero]
      change e (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
      rw [← e.map_zero, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    · intro i _ j _ hij
      have hk : (P i).asIdeal ≠ (P j).asIdeal := by
        intro h
        apply hij
        apply hi
        exact HeightOneSpectrum.ext h
      apply Ideal.isCoprime_iff_sup_eq.mpr
      exact (RingHom.ker_isMaximal_of_surjective _ (hf i)).coprime_of_ne
        (RingHom.ker_isMaximal_of_surjective _ (hf j)) hk
  refine ⟨⟨P, hi⟩, ?_, hfactor⟩
  intro i
  rw [idealAbsNorm_eq_natCard]
  exact Nat.card_congr ((f i).quotientKerEquivOfSurjective (hf i)).toEquiv

theorem eight_of_residue_product {K F : Type*} [Field K] [NumberField K] [Field F]
    (p : ℕ) (hp : p ≠ 0)
    (e : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → F)) :
    ∃ P : Fin 8 ↪ HeightOneSpectrum (𝓞 K), ∀ i, Ideal.absNorm (P i).asIdeal = Nat.card F := by
  obtain ⟨P, hP, _⟩ := factorization_of_residue_product p hp e
  exact ⟨P, hP⟩

end
end MO404462Q1

end

section

/-! Passing the reduction of an integral order to the ring of integers. -/

open scoped NumberField

namespace MO404462Q1

noncomputable section

/-- If the reduction of an order is reduced, lying over makes its map to the
integer-ring quotient injective. This uses no index computation. -/
theorem injective_reduction_of_integral {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]
    (hAB : Function.Injective (algebraMap A B)) (I : Ideal A) (J : Ideal B)
    (hI : I.IsRadical) (hJ : I.map (algebraMap A B) = J) :
    Function.Injective
      (Ideal.quotientMap J (algebraMap A B)
        (Ideal.map_le_iff_le_comap.mp hJ.le) : A ⧸ I →+* B ⧸ J) := by
  apply (RingHom.injective_iff_ker_eq_bot _).2
  apply le_antisymm ?_ bot_le
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  intro hx
  rw [RingHom.mem_ker, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hI.radical, Ideal.radical_eq_sInf,
    Ideal.mem_sInf]
  intro P hP
  let : P.IsPrime := hP.2
  have hk : RingHom.ker (algebraMap A B) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).1 hAB
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P (by rw [hk]; exact bot_le)
  have hI' : I ≤ Q.comap (algebraMap A B) := by
    change I ≤ Q.under A
    simpa only [hQ] using hP.1
  rw [← hJ] at hx
  have hq := Ideal.map_le_iff_le_comap.mpr hI' hx
  have : x ∈ Q.under A := hq
  simpa only [hQ] using this

/-- A product of fields of the expected cardinality in an integral order
already gives that product description for the ring of integers. -/
def residueProductOfOrder {A K F : Type*} [CommRing A] [Field K] [NumberField K] [Field F]
    (f : A →+* 𝓞 K) (hf : Function.Injective f) (p : ℕ) (hp : 0 < p)
    (e : (A ⧸ Ideal.span {(p : A)}) ≃+* (Fin 8 → F))
    (hcard : Nat.card F = p ^ 3) (hK : Module.finrank ℚ K = 24) :
    (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → F) := by
  letI : Algebra A (𝓞 K) := f.toAlgebra
  let : IsScalarTower ℤ A (𝓞 K) := IsScalarTower.of_algebraMap_eq (by
    intro z
    change (z : 𝓞 K) = f (z : A)
    simp)
  let : Algebra.IsIntegral A (𝓞 K) :=
    ⟨fun x => IsIntegral.tower_top (A := A) (x.isIntegral : IsIntegral ℤ x)⟩
  let I : Ideal A := Ideal.span {(p : A)}
  have hI : I.IsRadical := by
    intro x hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    have hpow : (e (Ideal.Quotient.mk I x)) ^ n = 0 := by
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn, map_zero]
    have heq : e (Ideal.Quotient.mk I x) = 0 := by
      ext i
      by_contra hne
      exact (pow_ne_zero n hne) (congrFun hpow i)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (heq.trans e.map_zero.symm))
  let J : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hJ : I.map (algebraMap A (𝓞 K)) = J := by
    simp [I, J, Ideal.map_span, Set.image_singleton]
  have hle : I ≤ J.comap f := by
    apply Ideal.map_le_iff_le_comap.mp
    exact hJ.le
  let g : A ⧸ I →+* 𝓞 K ⧸ J := Ideal.quotientMap J f hle
  have hg : Function.Injective g := injective_reduction_of_integral hf I J hI hJ
  have hJcard : Nat.card (𝓞 K ⧸ J) = p ^ 24 := by
    let : Infinite (𝓞 K) := Infinite.of_injective (algebraMap ℤ (𝓞 K))
      (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
    rw [← idealAbsNorm_eq_natCard, show J = Ideal.span {(p : 𝓞 K)} from rfl,
      Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hK]
  have hIfin : Finite (𝓞 K ⧸ J) := Nat.finite_of_card_ne_zero
    (by rw [hJcard]; exact pow_ne_zero _ hp.ne')
  have hIcard : Nat.card (A ⧸ I) = p ^ 24 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, hcard]
    norm_num [← pow_mul]
  have hb : Function.Bijective g :=
    (Nat.bijective_iff_injective_and_card g).2 ⟨hg, hIcard.trans hJcard.symm⟩
  exact (RingEquiv.ofBijective g hb).symm.trans e

end

end MO404462Q1

end

section

/-! Two-generator integral orders and their reductions. -/

open Polynomial NumberField
open scoped NumberField

namespace MO404462Q1

noncomputable section

abbrev DoubleOrder (c g : ℤ[X]) := AdjoinRoot (g.map (AdjoinRoot.of c))

/-- Reduction of a monogenic algebra commutes with reduction of its
coefficient ring. -/
def adjoinRootReduction {A B : Type*} [CommRing A] [CommRing B] (p : ℕ)
    (e : (A ⧸ Ideal.span {(p : A)}) ≃+* B) (h : A[X]) :
    (AdjoinRoot h ⧸ Ideal.span {(p : AdjoinRoot h)}) ≃+*
      AdjoinRoot (h.map (e.toRingHom.comp (Ideal.Quotient.mk _))) := by
  let I : Ideal A := Ideal.span {(p : A)}
  have hi : Ideal.span {(p : AdjoinRoot h)} = I.map (AdjoinRoot.of h) := by
    simp [I, Ideal.map_span, Set.image_singleton]
  refine (Ideal.quotEquivOfEq hi).trans ((AdjoinRoot.quotEquivQuotMap h I).toRingEquiv.trans ?_)
  exact AdjoinRoot.mapRingEquiv e _ _ (by rw [Polynomial.map_map]; exact Associated.refl _)

/-- Reduce the two monic relations before taking the iterated quotient. -/
def doubleOrderReduction (c g : ℤ[X]) (p : ℕ) :
    (DoubleOrder c g ⧸ Ideal.span {(p : DoubleOrder c g)}) ≃+*
      AdjoinRoot ((g.map (Int.castRingHom (ZMod p))).map
        (AdjoinRoot.of (c.map (Int.castRingHom (ZMod p))))) := by
  have hc : c.map ((Int.quotientSpanNatEquivZMod p).toRingHom.comp (Ideal.Quotient.mk _)) =
      c.map (Int.castRingHom (ZMod p)) := by congr 1
  let e : (AdjoinRoot c ⧸ Ideal.span {(p : AdjoinRoot c)}) ≃+*
      AdjoinRoot (c.map (Int.castRingHom (ZMod p))) :=
    hc ▸ adjoinRootReduction p (Int.quotientSpanNatEquivZMod p) c
  let u := adjoinRootReduction p e (g.map (AdjoinRoot.of c))
  have hu : (g.map (AdjoinRoot.of c)).map (e.toRingHom.comp (Ideal.Quotient.mk _)) =
      (g.map (Int.castRingHom (ZMod p))).map
        (AdjoinRoot.of (c.map (Int.castRingHom (ZMod p)))) := by
    simp only [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  exact hu ▸ u

/-- A root of a monic integral polynomial in the field determines a root in
the ring of integers. -/
theorem integral_root_of_rat_root {K : Type*} [Field K] [NumberField K] {f : ℤ[X]}
    (hm : f.Monic) {x : K} (hx : aeval x (f.map (Int.castRingHom ℚ)) = 0) :
    ∃ a : 𝓞 K, aeval a f = 0 := by
  have hx' : aeval x f = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    exact hx
  let a : 𝓞 K := ⟨x, ⟨f, hm, hx'⟩⟩
  refine ⟨a, ?_⟩
  apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hx'

/-- Adjoining integral roots of the two polynomials embeds the double order
when their rational degrees are coprime. -/
def doubleOrderEmbedding {K : Type*} [Field K] [NumberField K]
    {c g : ℤ[X]} (hc : c.Monic) (hg : g.Monic)
    (hcI : Irreducible (c.map (Int.castRingHom ℚ)))
    (hgI : Irreducible (g.map (Int.castRingHom ℚ)))
    (hcop : Nat.Coprime g.natDegree c.natDegree)
    (a b : 𝓞 K) (ha : aeval a c = 0) (hb : aeval b g = 0) :
    {f : DoubleOrder c g →+* 𝓞 K // Function.Injective f} := by
  let C := AdjoinRoot c
  let d := g.map (AdjoinRoot.of c)
  let f₀ : C →+* 𝓞 K := AdjoinRoot.lift (Int.castRingHom (𝓞 K)) a ha
  have h₀comp : f₀.comp (AdjoinRoot.of c) = Int.castRingHom (𝓞 K) := RingHom.ext_int _ _
  have heval : d.eval₂ f₀ b = 0 := by
    rw [eval₂_map, h₀comp]
    exact hb
  let f : AdjoinRoot d →+* 𝓞 K := AdjoinRoot.lift f₀ b heval
  let cQ := c.map (Int.castRingHom ℚ)
  let : Fact (Irreducible cQ) := ⟨hcI⟩
  let CQ := AdjoinRoot cQ
  let i₀ : C →+* CQ := AdjoinRoot.map (Int.castRingHom ℚ) c cQ dvd_rfl
  have hi₀ : Function.Injective i₀ :=
    adjoinRoot_map_injective _ (Int.cast_injective) hc
  let dQ := d.map i₀
  let i : AdjoinRoot d →+* AdjoinRoot dQ := AdjoinRoot.map i₀ d dQ dvd_rfl
  have hi : Function.Injective i := adjoinRoot_map_injective i₀ hi₀ (hg.map _)
  have hk : dQ = (g.map (Int.castRingHom ℚ)).map (algebraMap ℚ CQ) := by
    simp only [dQ, d, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hdeg : Module.finrank ℚ CQ = c.natDegree :=
    finrank_quotient_span_eq_natDegree.trans (hc.natDegree_map _)
  have hdQ : Irreducible dQ := by
    rw [hk]
    apply irreducible_map_rat_of_coprime hgI
    rwa [hg.natDegree_map, hdeg]
  let : Fact (Irreducible dQ) := ⟨hdQ⟩
  let ι : 𝓞 K →+* K := algebraMap (𝓞 K) K
  have hca : aeval (ι a) cQ = 0 := by
    change aeval (algebraMap (𝓞 K) K a) (c.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap ℚ (algebraMap (𝓞 K) K a) c]
    have h := aeval_algebraMap_apply K a c
    rw [h, ha, map_zero]
  let j₀ : CQ →+* K := AdjoinRoot.lift (algebraMap ℚ K) (ι a) hca
  have hj₀ : j₀.comp i₀ = ι.comp f₀ := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext_int _ _
    · change j₀ (i₀ (AdjoinRoot.root c)) = ι (f₀ (AdjoinRoot.root c))
      have hmap : i₀ (AdjoinRoot.root c) = AdjoinRoot.root cQ := AdjoinRoot.map_root ..
      have hjr : j₀ (AdjoinRoot.root cQ) = ι a := AdjoinRoot.lift_root hca
      have hfr : f₀ (AdjoinRoot.root c) = a := AdjoinRoot.lift_root ha
      rw [hmap, hjr, hfr]
  have hgb : dQ.eval₂ j₀ (ι b) = 0 := by
    rw [eval₂_map, hj₀, ← Polynomial.hom_eval₂, heval, map_zero]
  let j : AdjoinRoot dQ →+* K := AdjoinRoot.lift j₀ (ι b) hgb
  have hj : j.comp i = ι.comp f := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro z
      simpa only [RingHom.comp_apply, i, AdjoinRoot.map_of, j, f, AdjoinRoot.lift_of]
        using DFunLike.congr_fun hj₀ z
    · simp only [RingHom.comp_apply, i, j, f, AdjoinRoot.map_root, AdjoinRoot.lift_root]
  refine ⟨f, fun x y hxy => (j.injective.comp hi) ?_⟩
  exact (DFunLike.congr_fun hj x).trans ((congrArg ι hxy).trans (DFunLike.congr_fun hj y).symm)

end

end MO404462Q1

end

section

/-! Construct the product of residue fields from a squarefree split polynomial. -/

open Polynomial

namespace MO404462Q1

noncomputable section

/-- Evaluation at the distinct roots of a split monic polynomial identifies
its quotient with a product of copies of the base field. -/
def adjoinRootProductOfSplits {F : Type*} [Field F] [Finite F]
    {q : F[X]} (hm : q.Monic) (hs : q.Splits) (hsep : q.Separable)
    {n : ℕ} (hn : q.natDegree = n) :
    AdjoinRoot q ≃+* (Fin n → F) := by
  classical
  have hr : Fintype.card (q.rootSet F) = n := by
    rw [card_rootSet_eq_natDegree hsep (by simpa using hs), hn]
  let e : Fin n ≃ q.rootSet F := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hr.symm)
  let v (i : Fin n) : F := (e i).val
  have hv : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let g (i : Fin n) : AdjoinRoot q →+* F :=
    AdjoinRoot.lift (RingHom.id F) (v i) (by
      rw [eval₂_id]
      exact (hm.mem_rootSet.mp (e i).property))
  let ev : AdjoinRoot q →+* (Fin n → F) := {
    toFun := fun x i => g i x
    map_one' := funext fun i => (g i).map_one
    map_zero' := funext fun i => (g i).map_zero
    map_mul' := fun x y => funext fun i => (g i).map_mul x y
    map_add' := fun x y => funext fun i => (g i).map_add x y }
  have he : Function.Surjective ev := by
    intro r
    refine ⟨AdjoinRoot.mk q (Lagrange.interpolate Finset.univ v r), funext fun i => ?_⟩
    change g i (AdjoinRoot.mk q (Lagrange.interpolate Finset.univ v r)) = r i
    simp only [g, AdjoinRoot.lift_mk, eval₂_id]
    exact Lagrange.eval_interpolate_at_node r hv.injOn (Finset.mem_univ i)
  have hc : Nat.card (AdjoinRoot q) = Nat.card (Fin n → F) := by
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv, hn]
  let : Finite (AdjoinRoot q) := Finite.of_injective _ (AdjoinRoot.powerBasisAux' hm).equivFun.injective
  exact RingEquiv.ofBijective ev ((Nat.bijective_iff_surjective_and_card ev).2 ⟨he, hc⟩)

/-- A divisor of Frobenius minus the identity splits into distinct linear
factors over the finite field. -/
def adjoinRootProductOfFiniteField {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [CharP F p] {q : (ZMod p)[X]} (hm : q.Monic)
    {n : ℕ} (hn : q.natDegree = n) (hcard : p ∣ Fintype.card F)
    (hd : q ∣ X ^ Fintype.card F - X) :
    AdjoinRoot (q.map (algebraMap (ZMod p) F)) ≃+* (Fin n → F) := by
  have hd' : q.map (algebraMap (ZMod p) F) ∣ (X ^ Fintype.card F - X : F[X]) := by
    simpa using (map_dvd (algebraMap (ZMod p) F) hd)
  have ht : (X ^ Fintype.card F - X : F[X]).Separable :=
    galois_poly_separable p _ hcard
  have hs : (X ^ Fintype.card F - X : F[X]).Splits := by
    simpa using (FiniteField.splits_X_pow_card_sub_X p (K := F))
  exact adjoinRootProductOfSplits (hm.map _) (hs.of_dvd ht.ne_zero hd') (ht.of_dvd hd')
    ((hm.natDegree_map _).trans hn)

end

end MO404462Q1

end

section

/-! The two integral orders give the actual residues of the Q1 field. -/

open Polynomial NumberField OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField

namespace MO404462Q1

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev K := AdjoinRoot definingPolynomial

private theorem cubic_int_monic : (cubic : ℤ[X]).Monic := by unfold cubic; monicity!

private theorem cubic_int_natDegree : (cubic : ℤ[X]).natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem target_cubic_root : ∃ a : 𝓞 K, aeval a (cubic : ℤ[X]) = 0 := by
  have hx : aeval (AdjoinRoot.root definingPolynomial) definingPolynomial = 0 :=
    aeval_adjoinRoot_of_dvd dvd_rfl
  obtain ⟨a, ha⟩ := cubic_root_of_target_root hx
  rw [polynomial_cubicCoefficients] at ha
  exact integral_root_of_rat_root cubic_int_monic (by simpa [cubic] using ha)

theorem target_octic_root : ∃ b : K, aeval b (octic : ℚ[X]) = 0 := by
  have hx : aeval (AdjoinRoot.root definingPolynomial) definingPolynomial = 0 :=
    aeval_adjoinRoot_of_dvd dvd_rfl
  obtain ⟨b, hb⟩ := octic_root_of_target_root hx
  rw [polynomial_octicCoefficients] at hb
  exact ⟨b, hb⟩

private theorem target_reduction (p : ℕ) [Fact p.Prime] {g : ℤ[X]}
    (hg : g.Monic) (hdegree : g.natDegree = 8)
    (hgQ : Irreducible (g.map (Int.castRingHom ℚ)))
    (hroot : ∃ b : 𝓞 K, aeval b g = 0)
    (hc : Irreducible (cubic : (ZMod p)[X]))
    (hd : g.map (Int.castRingHom (ZMod p)) ∣ X ^ (p ^ 3) - X) :
    Nonempty ((𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → GaloisField p 3)) := by
  classical
  let cP := (cubic : ℤ[X]).map (Int.castRingHom (ZMod p))
  have hcP : cP = cubic := by simp [cP, cubic]
  let : Fact (Irreducible cP) := ⟨hcP.symm ▸ hc⟩
  let F := AdjoinRoot cP
  let : Fintype F := Fintype.ofEquiv _
    (AdjoinRoot.powerBasisAux' (cubic_int_monic.map (Int.castRingHom (ZMod p)))).equivFun.toEquiv.symm
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hfin : Module.finrank (ZMod p) F = 3 :=
    finrank_quotient_span_eq_natDegree.trans ((cubic_int_monic.natDegree_map _).trans cubic_int_natDegree)
  have hfcard : Fintype.card F = p ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hfin]
  let ef := GaloisField.algEquivGaloisFieldOfFintype (p := p) (n := 3) (K := F) hfcard
  have hdp : g.map (Int.castRingHom (ZMod p)) ∣ X ^ Fintype.card F - X := hfcard.symm ▸ hd
  have hpCard : p ∣ Fintype.card F := hfcard.symm ▸ dvd_pow_self p (by decide : 3 ≠ 0)
  let eprod := adjoinRootProductOfFiniteField (F := F) (hg.map (Int.castRingHom (ZMod p)))
    ((hg.natDegree_map _).trans hdegree) hpCard hdp
  let er := (doubleOrderReduction (cubic : ℤ[X]) g p).trans
    (eprod.trans (RingEquiv.piCongrRight fun _ => ef.toRingEquiv))
  obtain ⟨a, ha⟩ := target_cubic_root
  obtain ⟨b, hb⟩ := hroot
  let f := doubleOrderEmbedding cubic_int_monic hg
    (by simpa [cubic] using cubic_irreducible) hgQ
    (by rw [hdegree, cubic_int_natDegree]; decide) a b ha hb
  have hK : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  exact ⟨residueProductOfOrder f.val f.property p (Fact.out : p.Prime).pos er
    (GaloisField.card p 3 (by decide)) hK⟩

theorem target_residue_product_two :
    Nonempty ((𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) ≃+* (Fin 8 → GaloisField 2 3)) := by
  obtain ⟨x, hx⟩ := target_octic_root
  obtain ⟨y, hy⟩ := g_root_of_octic_root hx
  have he := target_reduction 2 gInt_monic gInt_natDegree g_rat_irreducible
    (integral_root_of_rat_root gInt_monic hy) cubic_mod_two_irreducible gMod2_dvd_X_pow_sub_X
  exact he

theorem target_residue_product_three :
    Nonempty ((𝓞 K ⧸ Ideal.span {(3 : 𝓞 K)}) ≃+* (Fin 8 → GaloisField 3 3)) := by
  obtain ⟨x, hx⟩ := target_octic_root
  have hx' : aeval x (hInt.map (Int.castRingHom ℚ)) = 0 := octicInt_map_rat.symm ▸ hx
  have he := target_reduction 3 hInt_monic hInt_natDegree (octicInt_map_rat.symm ▸ octic_irreducible)
    (integral_root_of_rat_root hInt_monic hx') c_mod_three_irreducible hMod3_dvd_X_pow_sub_X
  exact he

/-- The polynomial ideal `(2)` is the product of eight distinct prime ideals
of absolute norm `2^3`. -/
theorem target_prime_factorization_two :
    ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ i, Ideal.absNorm (P i).asIdeal = 2 ^ 3) ∧
      (∏ i, (P i).asIdeal) = Ideal.span {(2 : 𝓞 K)} := by
  obtain ⟨e⟩ := target_residue_product_two
  simpa only [GaloisField.card 2 3 (by decide), Nat.cast_ofNat] using
    (factorization_of_residue_product 2 (by decide) e)

/-- The polynomial ideal `(3)` is the product of eight distinct prime ideals
of absolute norm `3^3`. -/
theorem target_prime_factorization_three :
    ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ i, Ideal.absNorm (P i).asIdeal = 3 ^ 3) ∧
      (∏ i, (P i).asIdeal) = Ideal.span {(3 : 𝓞 K)} := by
  obtain ⟨e⟩ := target_residue_product_three
  simpa only [GaloisField.card 3 3 (by decide), Nat.cast_ofNat] using
    (factorization_of_residue_product 3 (by decide) e)

end

end MO404462Q1

end

section

/-! The field discriminant follows from the three integral families and the
discriminant tower formula for the cubic subfield. -/

namespace MO404462Q1

open Polynomial NumberField TensorProduct OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField TensorProduct

noncomputable section

private theorem discr_adjoinRoot_powerFamily {f : ℚ[X]} [Fact (Irreducible f)]
    (hm : f.Monic) :
    Algebra.discr ℚ (fun i : Fin f.natDegree => (AdjoinRoot.root f) ^ (i : ℕ)) = f.discr := by
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  have hp := discr_powerBasis_eq_polynomial_discr pb
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm] at hp
  change Algebra.discr ℚ (AdjoinRoot.powerBasisAux hm.ne_zero) = f.discr at hp
  simpa only [AdjoinRoot.powerBasisAux, Module.Basis.coe_mk] using hp

private theorem intCast_discr_integralPowers {f : ℚ[X]} [Fact (Irreducible f)]
    (hm : f.Monic) (a : 𝓞 (AdjoinRoot f))
    (ha : algebraMap (𝓞 (AdjoinRoot f)) (AdjoinRoot f) a = AdjoinRoot.root f) :
    (Algebra.discr ℤ (fun i : Fin f.natDegree => a ^ (i : ℕ)) : ℚ) = f.discr := by
  rw [intCast_discr_integralFamily]
  simp only [map_pow, ha]
  exact discr_adjoinRoot_powerFamily hm

private theorem intCast_discr_productPowers {K : Type*} [Field K] [NumberField K]
    {f g : ℚ[X]} [Fact (Irreducible f)] [Fact (Irreducible g)]
    (hf : f.Monic) (hg : g.Monic)
    (hcop : Nat.Coprime f.natDegree g.natDegree)
    (hd : Module.finrank ℚ K = f.natDegree * g.natDegree)
    (a b : 𝓞 K) (ha : aeval (algebraMap (𝓞 K) K a) f = 0)
    (hb : aeval (algebraMap (𝓞 K) K b) g = 0) :
    (Algebra.discr ℤ (fun i : Fin f.natDegree × Fin g.natDegree =>
      a ^ (i.1 : ℕ) * b ^ (i.2 : ℕ)) : ℚ) =
      f.discr ^ g.natDegree * g.discr ^ f.natDegree := by
  let P := AdjoinRoot.powerBasisAux hf.ne_zero
  let Q := AdjoinRoot.powerBasisAux hg.ne_zero
  let e := tensorEquivOfRoots ha hb hcop hd
  have he : (fun i : Fin f.natDegree × Fin g.natDegree =>
      algebraMap (𝓞 K) K (a ^ (i.1 : ℕ) * b ^ (i.2 : ℕ))) =
      e ∘ (P.tensorProduct Q) := by
    funext i
    change _ = e ((P.tensorProduct Q) i)
    rw [Module.Basis.tensorProduct_apply']
    have hP : P i.1 = (AdjoinRoot.root f) ^ (i.1 : ℕ) := by simp [P, AdjoinRoot.powerBasisAux]
    have hQ : Q i.2 = (AdjoinRoot.root g) ^ (i.2 : ℕ) := by simp [Q, AdjoinRoot.powerBasisAux]
    rw [hP, hQ]
    change _ = tensorEquivOfRoots ha hb hcop hd (_ ⊗ₜ _)
    rw [tensorEquivOfRoots_tmul]
    simp only [map_mul, map_pow]
    have hpa := AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) _ ha
    have hqb := AdjoinRoot.liftAlgHom_root g (Algebra.ofId ℚ K) _ hb
    rw [show rootLift f _ ha (AdjoinRoot.root f) = _ from hpa,
      show rootLift g _ hb (AdjoinRoot.root g) = _ from hqb]
  rw [intCast_discr_integralFamily, he, ← Algebra.discr_eq_discr_of_algEquiv]
  have hP : Algebra.discr ℚ P = f.discr := by
    simpa only [P, AdjoinRoot.powerBasisAux, Module.Basis.coe_mk] using discr_adjoinRoot_powerFamily hf
  have hQ : Algebra.discr ℚ Q = g.discr := by
    simpa only [Q, AdjoinRoot.powerBasisAux, Module.Basis.coe_mk] using discr_adjoinRoot_powerFamily hg
  calc
    _ = Algebra.discr ℚ P ^ Fintype.card (Fin g.natDegree) *
        Algebra.discr ℚ Q ^ Fintype.card (Fin f.natDegree) := discr_tensorProduct P Q
    _ = _ := by rw [hP, hQ, Fintype.card_fin, Fintype.card_fin]

theorem integral_adjoinRoot {p : ℤ[X]} (hp : p.Monic) {f : ℚ[X]}
    (hmap : p.map (Int.castRingHom ℚ) = f) :
    IsIntegral ℤ (AdjoinRoot.root f) := by
  refine ⟨p, hp, ?_⟩
  change aeval (AdjoinRoot.root f) p = 0
  rw [← aeval_map_algebraMap ℚ (AdjoinRoot.root f) p]
  change aeval (AdjoinRoot.root f) (p.map (Int.castRingHom ℚ)) = 0
  rw [hmap]
  exact aeval_adjoinRoot_of_dvd dvd_rfl

private def targetIntPolynomial : ℤ[X] :=
  X^24 + 3*X^23 - 2*X^22 - 43*X^21 + 81*X^20 + 1579*X^19 + 2434*X^18 -
    5192*X^17 + 4678*X^16 - 41425*X^15 + 423527*X^14 + 1352722*X^13 +
    5199537*X^12 - 13364304*X^11 - 138065100*X^10 + 228783352*X^9 +
    1254448448*X^8 - 3179566016*X^7 + 4205123840*X^6 + 139822208*X^5 -
    31439415040*X^4 + 28607489536*X^3 + 330701977600*X^2 -
    807251576832*X + 635017424896

private theorem targetIntPolynomial_map : targetIntPolynomial.map (Int.castRingHom ℚ) =
    definingPolynomial := by
  simp [targetIntPolynomial, definingPolynomial]

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Irreducible (cubic : ℚ[X])) := ⟨cubic_irreducible⟩
local instance : Fact (Irreducible (octic : ℚ[X])) := ⟨octic_irreducible⟩
local instance : Fact (Irreducible (gInt.map (Int.castRingHom ℚ))) := ⟨g_rat_irreducible⟩


private abbrev CubicField := AdjoinRoot (cubic : ℚ[X])

private theorem K_finrank : Module.finrank ℚ K = 24 :=
  finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree

private theorem cubic_degree : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!

private theorem cubic_finrank : Module.finrank ℚ CubicField = 3 :=
  finrank_quotient_span_eq_natDegree.trans cubic_degree

private theorem target_discr_upper : (discr K).natAbs ≤ 163^16 := by
  have hp : targetIntPolynomial.Monic := by unfold targetIntPolynomial; monicity!
  have hm : definingPolynomial.Monic := by unfold definingPolynomial; monicity!
  let a : 𝓞 K := ⟨AdjoinRoot.root definingPolynomial, integral_adjoinRoot hp targetIntPolynomial_map⟩
  let v : Fin definingPolynomial.natDegree → 𝓞 K := fun i => a ^ (i : ℕ)
  have hV : Algebra.discr ℤ v = primitiveOrderDiscriminant := by
    apply (Int.cast_injective (α := ℚ))
    exact (intCast_discr_integralPowers hm a rfl).trans discr_targetPolynomial
  obtain ⟨dv, hv⟩ := discr_integralFamily_eq_sq_mul (by simpa using K_finrank.trans definingPolynomial_natDegree.symm) v
  have hPrim : discr K ∣ primitiveOrderDiscriminant := by
    rw [← hV, hv]
    exact dvd_mul_left _ _
  obtain ⟨b, hb⟩ := target_cubic_root
  obtain ⟨x, hx⟩ := target_octic_root
  obtain ⟨y, hy⟩ := g_root_of_octic_root hx
  have hx' : aeval x (hInt.map (Int.castRingHom ℚ)) = 0 := octicInt_map_rat.symm ▸ hx
  obtain ⟨gRoot, hgr⟩ := integral_root_of_rat_root gInt_monic hy
  obtain ⟨hRoot, hhr⟩ := integral_root_of_rat_root hInt_monic hx'
  have hbr : aeval (algebraMap (𝓞 K) K b) (cubic : ℚ[X]) = 0 := by
    have hh := aeval_algebraMap_apply K b (cubic : ℤ[X])
    rw [hb, map_zero] at hh
    rw [← aeval_map_algebraMap ℚ] at hh
    simpa [cubic] using hh
  have octic_degree : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have g_degree := (gInt_monic.natDegree_map (Int.castRingHom ℚ)).trans gInt_natDegree
  have hTwo : discr K ∣ orderDiscriminantAtTwo := by
    let f := (cubic : ℚ[X])
    let g := gInt.map (Int.castRingHom ℚ)
    have ha : aeval (algebraMap (𝓞 K) K gRoot) g = 0 := by
      rw [show g = gInt.map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap ℚ,
        aeval_algebraMap_apply K, hgr, map_zero]
    let w : Fin f.natDegree × Fin g.natDegree → 𝓞 K := fun i =>
      b ^ (i.1 : ℕ) * gRoot ^ (i.2 : ℕ)
    have hpq : f.natDegree * g.natDegree = 24 := by rw [cubic_degree, g_degree]
    have hw : Algebra.discr ℤ w = orderDiscriminantAtTwo := by
      apply (Int.cast_injective (α := ℚ))
      have ht := intCast_discr_productPowers (f := f) (g := g)
        (by unfold f cubic; monicity!) (gInt_monic.map _)
        (by rw [cubic_degree, g_degree]; decide) (K_finrank.trans hpq.symm) b gRoot hbr ha
      refine ht.trans ?_
      rw [cubic_degree, g_degree, discr_cubicPolynomial, discr_gPolynomial]
      norm_num [orderDiscriminantAtTwo]
    obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (by simpa using K_finrank.trans hpq.symm) w
    rw [← hw, h]
    exact dvd_mul_left _ _
  have hThree : discr K ∣ orderDiscriminantAtThree := by
    let f := (cubic : ℚ[X])
    let g := (octic : ℚ[X])
    have ha : aeval (algebraMap (𝓞 K) K hRoot) g = 0 := by
      rw [show g = hInt.map (algebraMap ℤ ℚ) from octicInt_map_rat.symm,
        aeval_map_algebraMap ℚ, aeval_algebraMap_apply K, hhr, map_zero]
    let w : Fin f.natDegree × Fin g.natDegree → 𝓞 K := fun i =>
      b ^ (i.1 : ℕ) * hRoot ^ (i.2 : ℕ)
    have hpq : f.natDegree * g.natDegree = 24 := by rw [cubic_degree, octic_degree]
    have hw : Algebra.discr ℤ w = orderDiscriminantAtThree := by
      apply (Int.cast_injective (α := ℚ))
      have ht := intCast_discr_productPowers (f := f) (g := g)
        (by unfold f cubic; monicity!) (by unfold g octic; monicity!)
        (by rw [cubic_degree, octic_degree]; decide) (K_finrank.trans hpq.symm) b hRoot hbr ha
      refine ht.trans ?_
      rw [cubic_degree, octic_degree, discr_cubicPolynomial, discr_octicPolynomial]
      norm_num [orderDiscriminantAtThree]
    obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (by simpa using K_finrank.trans hpq.symm) w
    rw [← hw, h]
    exact dvd_mul_left _ _
  have hd := Int.dvd_coe_gcd hPrim (Int.dvd_coe_gcd hTwo hThree)
  rw [gcd_order_discriminants] at hd
  exact Nat.le_of_dvd (by decide)
    (Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hd))

theorem cubic_discr_natAbs : (discr CubicField).natAbs = 163^2 := by
  have hmap : (cubic : ℤ[X]).map (Int.castRingHom ℚ) = cubic := by simp [cubic]
  have hm : (cubic : ℚ[X]).Monic := by unfold cubic; monicity!
  let a : 𝓞 CubicField := ⟨AdjoinRoot.root (cubic : ℚ[X]),
    integral_adjoinRoot (by unfold cubic; monicity!) hmap⟩
  let v : Fin (cubic : ℚ[X]).natDegree → 𝓞 CubicField := fun i => a ^ (i : ℕ)
  have hv : Algebra.discr ℤ v = 163^2 := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    exact (intCast_discr_integralPowers hm a rfl).trans discr_cubicPolynomial
  obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (by simpa [cubic_degree] using cubic_finrank) v
  have hh : (163 : ℕ)^2 = d.natAbs^2 * (discr CubicField).natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_mul, show (163 : ℤ).natAbs = 163 from rfl]
      using congrArg Int.natAbs (hv.symm.trans h)
  have hdiv : d.natAbs ∣ (163 : ℕ) := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [hh]
    exact dvd_mul_right _ _
  rcases (Nat.dvd_prime (by norm_num : (163 : ℕ).Prime)).mp hdiv with h₁ | h₁
  · rw [h₁, one_pow, one_mul] at hh
    exact hh.symm
  · rw [h₁] at hh
    have ha : (discr CubicField).natAbs = 1 := by norm_num at hh; omega
    have hp := abs_discr_gt_two (K := CubicField) (by rw [cubic_finrank]; decide)
    rw [← Int.natCast_natAbs, ha] at hp
    norm_num at hp

/-- The absolute discriminant of the specified degree-24 field. -/
theorem target_discriminant_abs : |discr K| = (163 : ℤ)^16 := by
  obtain ⟨b, hb⟩ := target_cubic_root
  have hbr : aeval (algebraMap (𝓞 K) K b) (cubic : ℚ[X]) = 0 := by
    have hh := aeval_algebraMap_apply K b (cubic : ℤ[X])
    rw [hb, map_zero] at hh
    rw [← aeval_map_algebraMap ℚ] at hh
    simpa [cubic] using hh
  let e : CubicField →ₐ[ℚ] K := rootLift (cubic : ℚ[X]) _ hbr
  let : Algebra CubicField K := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ CubicField K := IsScalarTower.of_algebraMap_eq (fun q => (e.commutes q).symm)
  have hh := Module.finrank_mul_finrank ℚ CubicField K
  rw [cubic_finrank, K_finrank] at hh
  have hrel : Module.finrank CubicField K = 8 := by omega
  have hdiv : 163^16 ∣ (discr K).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow CubicField (𝓞 CubicField)
      K (𝓞 K), cubic_discr_natAbs, hrel, ← pow_mul]
    exact dvd_mul_left _ _
  have hlow := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hdiv
  rw [← Int.natCast_natAbs, le_antisymm target_discr_upper hlow, Nat.cast_pow, Nat.cast_ofNat]

end
end MO404462Q1

end
