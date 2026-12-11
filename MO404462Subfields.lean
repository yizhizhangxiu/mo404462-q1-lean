import MO404462PolynomialCertificate
import MO404462Target
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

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
