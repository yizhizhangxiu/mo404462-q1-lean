
import MO404462QuarticExtension
import MO404462TargetDiscriminant
import Mathlib.GroupTheory.GroupAction.Defs

/-! The target's cyclic quartic extension is unramified at all finite
places.  The discriminants are bounded using its cyclic cubic subfield. -/

namespace MO404462Q1

open Polynomial NumberField OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Irreducible (cubic : ℚ[X])) := ⟨cubic_irreducible⟩

private abbrev K := AdjoinRoot definingPolynomial
private abbrev C := AdjoinRoot (cubic : ℚ[X])

private def nextRoot {F : Type*} [CommRing F] (x : F) : F := -x^2 + 11*x + 13
private def prevRoot {F : Type*} [CommRing F] (x : F) : F := x^2 - 12*x - 2

private theorem cubic_root_orbit {F : Type*} [CommRing F] {x : F} (hx : x^3 - 11*x^2 - 14*x - 1 = 0) (y : F) :
    (y-x) * (y-nextRoot x) * (y-prevRoot x) = y^3 - 11*y^2 - 14*y - 1 := by
  unfold nextRoot prevRoot
  linear_combination ((12 - x) * y + (x^2 - 12*x - 1)) * hx

private theorem next_next {F : Type*} [CommRing F] {x : F} (hx : x^3 - 11*x^2 - 14*x - 1 = 0) :
    nextRoot (nextRoot x) = prevRoot x := by
  unfold nextRoot prevRoot
  linear_combination (11-x) * hx

private theorem prev_prev {F : Type*} [CommRing F] {x : F} (hx : x^3 - 11*x^2 - 14*x - 1 = 0) :
    prevRoot (prevRoot x) = nextRoot x := by
  unfold nextRoot prevRoot
  linear_combination (x-13) * hx

private theorem next_prev {F : Type*} [CommRing F] {x : F} (hx : x^3 - 11*x^2 - 14*x - 1 = 0) :
    nextRoot (prevRoot x) = x := by
  unfold nextRoot prevRoot
  linear_combination (13-x) * hx

private theorem prev_next {F : Type*} [CommRing F] {x : F} (hx : x^3 - 11*x^2 - 14*x - 1 = 0) :
    prevRoot (nextRoot x) = x := by
  unfold nextRoot prevRoot
  linear_combination (x-11) * hx

/-- An automorphism of order dividing four fixes each root of the cyclic
cubic, whose three roots are rational polynomials in any one of them. -/
theorem cubicRoot_fixed_of_pow_four {F : Type*} [Field F] [Algebra ℚ F]
    (a : F ≃ₐ[ℚ] F) (h4 : a ^ 4 = 1) {x : F}
    (hroot : aeval x (cubic : ℚ[X]) = 0) : a x = x := by
  have hx : x^3 - 11*x^2 - 14*x - 1 = 0 := by simpa [cubic, map_ofNat] using hroot
  have hy : (a x)^3 - 11*(a x)^2 - 14*a x - 1 = 0 := by
    simpa only [map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero] using congrArg a hx
  have hz := (cubic_root_orbit hx (a x)).trans hy
  have hn (z : F) : a (nextRoot z) = nextRoot (a z) := by simp [nextRoot, map_ofNat]
  have hp (z : F) : a (prevRoot z) = prevRoot (a z) := by simp [prevRoot, map_ofNat]
  have ha (h : a (a (a x)) = x) : a x = x := by
    calc
      a x = a (a (a (a x))) := congrArg a h.symm
      _ = x := congrArg (fun g : F ≃ₐ[ℚ] F => g x) h4
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · have hi := sub_eq_zero.mp h
      apply ha
      have h2 : a (a x) = prevRoot x := by
        calc
          _ = a (nextRoot x) := congrArg a hi
          _ = _ := by rw [hn, hi, next_next hx]
      rw [h2, hp, hi, prev_next hx]
  · have hi := sub_eq_zero.mp h
    apply ha
    have h2 : a (a x) = nextRoot x := by
      calc
        _ = a (prevRoot x) := congrArg a hi
        _ = _ := by rw [hp, hi, prev_prev hx]
    rw [h2, hn, hi, next_prev hx]

theorem cubic_root_in_quarticBase : ∃ x : QuarticBase, aeval x (cubic : ℚ[X]) = 0 := by
  have hx : aeval (AdjoinRoot.root definingPolynomial) definingPolynomial = 0 :=
    aeval_adjoinRoot_of_dvd dvd_rfl
  obtain ⟨x, hroot⟩ := cubic_root_of_target_root hx
  rw [polynomial_cubicCoefficients] at hroot
  have hfix : x ∈ QuarticBase := by
    apply (IntermediateField.mem_fixedField_iff _ _).2
    have hle : Subgroup.zpowers quarticGenerator ≤ MulAction.stabilizer (K ≃ₐ[ℚ] K) x :=
      Subgroup.zpowers_le.mpr (cubicRoot_fixed_of_pow_four quarticGenerator
        (quarticGenerator_order ▸ pow_orderOf_eq_one quarticGenerator) hroot)
    exact fun g hg => hle hg
  refine ⟨⟨x, hfix⟩, ?_⟩
  apply (algebraMap QuarticBase K).injective
  rw [← aeval_algebraMap_apply K, map_zero]
  exact hroot

theorem quarticBase_le_quadraticFixedField : QuarticBase ≤ QuadraticFixedField :=
  IntermediateField.fixedField_le (Subgroup.zpowers_le.mpr
    (Subgroup.npow_mem_zpowers quarticGenerator 2))

private theorem discr_dvd_from_cubicRoot (M : Type*) [Field M] [NumberField M]
    (m : ℕ) (hm : Module.finrank ℚ M = 3 * m)
    (h : ∃ x : M, aeval x (cubic : ℚ[X]) = 0) : 163^(2*m) ∣ (discr M).natAbs := by
  obtain ⟨x, hx⟩ := h
  let e : C →ₐ[ℚ] M := rootLift (cubic : ℚ[X]) x hx
  let : Algebra C M := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ C M := IsScalarTower.of_algebraMap_eq (fun a => (e.commutes a).symm)
  have hC : Module.finrank ℚ C = 3 :=
    finrank_quotient_span_eq_natDegree.trans (by unfold cubic; compute_degree!)
  have hd := Module.finrank_mul_finrank ℚ C M
  rw [hC, hm] at hd
  have hr : Module.finrank C M = m := by omega
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow C (𝓞 C) M (𝓞 M),
    cubic_discr_natAbs, hr, ← pow_mul]
  exact dvd_mul_left _ _

private theorem discr_dvd_of_target_tower (M : IntermediateField ℚ K)
    (m d : ℕ) (hm : Module.finrank M K = m) (hm0 : m ≠ 0)
    (hd : d*m = 16) : (discr M).natAbs ∣ 163^d := by
  have hk : (discr K).natAbs = (163 : ℕ)^16 := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_natAbs, target_discriminant_abs,
      Nat.cast_pow, Nat.cast_ofNat]
  apply (Nat.pow_dvd_pow_iff hm0).mp
  rw [← pow_mul, hd, ← hk, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    M (𝓞 M) K (𝓞 K), hm]
  exact dvd_mul_left _ _

theorem quarticBase_discr_natAbs : (discr QuarticBase).natAbs = 163^4 :=
  Nat.dvd_antisymm
    (discr_dvd_of_target_tower QuarticBase 4 4 quarticBase_relDegree (by decide) (by decide))
    (discr_dvd_from_cubicRoot QuarticBase 2 quarticBase_degree cubic_root_in_quarticBase)

theorem quadraticFixedField_discr_natAbs : (discr QuadraticFixedField).natAbs = 163^8 := by
  obtain ⟨x, hx⟩ := cubic_root_in_quarticBase
  let f := IntermediateField.inclusion quarticBase_le_quadraticFixedField
  apply Nat.dvd_antisymm
    (discr_dvd_of_target_tower QuadraticFixedField 2 8 quadraticFixedField_relDegree
      (by decide) (by decide))
  apply discr_dvd_from_cubicRoot QuadraticFixedField 4 quadraticFixedField_degree
  exact ⟨f x, by rw [aeval_algHom_apply, hx, map_zero]⟩

theorem quarticBase_differentIdeal_eq_top :
    differentIdeal (𝓞 QuarticBase) (𝓞 K) = ⊤ := by
  have hk : (discr K).natAbs = (163 : ℕ)^16 := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_natAbs, target_discriminant_abs,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow QuarticBase (𝓞 QuarticBase)
    K (𝓞 K), quarticBase_discr_natAbs, quarticBase_relDegree, ← pow_mul] at hk
  apply Ideal.absNorm_eq_one_iff.mp
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 163^(4*4))
    (hk.trans (by rw [one_mul]))

theorem quarticBase_isUnramifiedAt (P : Ideal (𝓞 K)) [P.IsMaximal] :
    Algebra.IsUnramifiedAt (𝓞 QuarticBase) P := by
  apply not_dvd_differentIdeal_iff.mp
  rw [quarticBase_differentIdeal_eq_top]
  exact fun h => Ideal.IsMaximal.ne_top ‹P.IsMaximal› (top_unique (Ideal.dvd_iff_le.mp h))

end
end MO404462Q1
