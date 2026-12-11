
import MO404462QuarticExtension
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Topology.Order.IntermediateValue

/-! The sextic fixed field is totally real. -/

namespace MO404462Q1

open Polynomial PolynomialCertificate QuarticCertificate OMA.S_mo_404462 NumberField
open scoped IntermediateField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

private def tracePolynomial {R : Type*} [Ring R] : R[X] :=
  X^3 - 36*X^2 + 269*X + 65

private theorem tracePolynomial_monic {R : Type*} [Ring R] : (tracePolynomial : R[X]).Monic := by
  unfold tracePolynomial
  monicity!

private theorem tracePolynomial_natDegree {R : Type*} [Ring R] [Nontrivial R] :
    (tracePolynomial : R[X]).natDegree = 3 := by
  unfold tracePolynomial
  compute_degree!

private theorem tracePolynomial_irreducible : Irreducible (tracePolynomial : ℚ[X]) := by
  have hm : (tracePolynomial : ℤ[X]).Monic := tracePolynomial_monic
  have hd : (tracePolynomial : ℤ[X]).natDegree = 3 := tracePolynomial_natDegree
  have hneq : (tracePolynomial : ℤ[X]) ≠ 1 := by
    intro h
    simp [h] at hd
  have hi : Irreducible (tracePolynomial : ℤ[X]) := by
    apply (hm.irreducible_iff_lt_natDegree_lt hneq).2
    intro r hr hdeg hdiv
    have hpos : r.natDegree ∈ Finset.Ioc 0 1 := by simpa [hd] using hdeg
    have hd₁ : r.natDegree = 1 := by simp at hpos; omega
    have hd' := map_dvd (Int.castRingHom (ZMod 2)) hdiv
    have he : (tracePolynomial : ℤ[X]).map (Int.castRingHom (ZMod 2)) = tracePolynomial :=
      by simp [tracePolynomial]
    rw [he] at hd'
    obtain ⟨a, ha⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)).mpr
        ((hr.natDegree_map (Int.castRingHom (ZMod 2))).trans hd₁))
    have hb := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans hd')
    unfold IsRoot tracePolynomial at hb
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat] at hb
    fin_cases a <;> revert hb <;> decide
  simpa [tracePolynomial] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

private theorem sextic_polynomial : polynomial sexticCoefficients =
    (X^6 - 3*X^5 - 33*X^4 + 71*X^3 + 233*X^2 - 269*X + 65 : ℚ[X]) := by
  simp only [sexticCoefficients, polynomial, map_ofNat, map_one, map_neg]
  ring

private theorem trace_root_of_sextic_root {A : Type*} [CommRing A] [Algebra ℚ A]
    {x : A} (h : aeval x (polynomial sexticCoefficients) = 0) :
    aeval (x^2-x) (tracePolynomial : ℚ[X]) = 0 := by
  convert h using 1
  simp [tracePolynomial, sextic_polynomial, map_ofNat]
  ring

private theorem sexticRoot_generates {θ : QuarticBase}
    (hθ : aeval θ (polynomial sexticCoefficients) = 0)
    (hn : quarticBaseNormalizer θ = 1 - θ) : ℚ⟮θ⟯ = ⊤ := by
  let u := θ^2-θ
  let E := ℚ⟮u⟯
  let F := ℚ⟮θ⟯
  let B := quarticBaseNormalizer
  have hB : B u = u := by
    simp only [B, u, map_sub, map_pow, hn]
    ring
  have hfix : E ≤ IntermediateField.fixedField (Subgroup.zpowers B) := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    apply (IntermediateField.mem_fixedField_iff _ _).2
    have hle : Subgroup.zpowers B ≤ MulAction.stabilizer (QuarticBase ≃ₐ[ℚ] QuarticBase) u :=
      Subgroup.zpowers_le.mpr hB
    exact fun g hg => hle hg
  have hθE : θ ∉ E := by
    intro h
    have he := (IntermediateField.mem_fixedField_iff _ _).mp (hfix h) B (Subgroup.mem_zpowers B)
    change quarticBaseNormalizer θ = θ at he
    have ht : θ = 1 / 2 := by linear_combination (hn.symm.trans he).symm / 2
    rw [ht, sextic_polynomial] at hθ
    norm_num [map_ofNat] at hθ
  have hEF : E ≤ F := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    exact sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ θ) 2)
      (IntermediateField.mem_adjoin_simple_self ℚ θ)
  have hE : Module.finrank ℚ E = 3 := by
    have hm := minpoly.eq_of_irreducible_of_monic tracePolynomial_irreducible
      (trace_root_of_sextic_root hθ) tracePolynomial_monic
    rw [IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic u).isIntegral,
      ← hm, tracePolynomial_natDegree]
  have hFdiv : Module.finrank ℚ F ∣ 6 := by
    rw [← quarticBase_degree]
    simpa only [IntermediateField.finrank_top'] using
      IntermediateField.finrank_dvd_of_le_right (show F ≤ ⊤ from le_top)
  have hFpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hFle : Module.finrank ℚ F ≤ 6 := Nat.le_of_dvd (by decide) hFdiv
  have hEFdiv := IntermediateField.finrank_dvd_of_le_right hEF
  rw [hE] at hEFdiv
  obtain ⟨j, hj⟩ := hEFdiv
  have h : Module.finrank ℚ F = 3 ∨ Module.finrank ℚ F = 6 := by omega
  rcases h with h | h
  · have h' : E = F := IntermediateField.eq_of_le_of_finrank_eq hEF (hE.trans h.symm)
    exact (hθE (h' ▸ IntermediateField.mem_adjoin_simple_self ℚ θ)).elim
  · exact IntermediateField.eq_of_le_of_finrank_eq le_top
      (by simpa only [IntermediateField.finrank_top', quarticBase_degree] using h)

private theorem tracePoly_real_roots :
    (tracePolynomial : ℝ[X]).roots.card = 3 ∧
      ∀ r : ℝ, r ∈ (tracePolynomial : ℝ[X]).roots → -(1/4 : ℝ) < r := by
  classical
  let p := (tracePolynomial : ℝ[X])
  have ha : 0 ∈ Set.Icc (p.eval (-6/25)) (p.eval 0) := by norm_num [p, tracePolynomial]
  have hb : 0 ∈ Set.Icc (p.eval 12) (p.eval 10) := by norm_num [p, tracePolynomial]
  have hc : 0 ∈ Set.Icc (p.eval 24) (p.eval 30) := by norm_num [p, tracePolynomial]
  obtain ⟨r₀, h₀, hr₀⟩ := intermediate_value_Icc (by norm_num : (-6/25 : ℝ) ≤ 0)
    p.continuous.continuousOn ha
  obtain ⟨r₁, h₁, hr₁⟩ := intermediate_value_Icc' (by norm_num : (10 : ℝ) ≤ 12)
    p.continuous.continuousOn hb
  obtain ⟨r₂, h₂, hr₂⟩ := intermediate_value_Icc (by norm_num : (24 : ℝ) ≤ 30)
    p.continuous.continuousOn hc
  have e₀₁ : r₀ ≠ r₁ := by have := h₀.2; have := h₁.1; linarith
  have e₀₂ : r₀ ≠ r₂ := by have := h₀.2; have := h₂.1; linarith
  have e₁₂ : r₁ ≠ r₂ := by have := h₁.2; have := h₂.1; linarith
  have hset : p.roots = ({r₀, r₁, r₂} : Finset ℝ).val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h <;> subst r <;> assumption
    · simp [p, tracePolynomial_natDegree, e₀₁, e₀₂, e₁₂]
    · exact tracePolynomial_monic.ne_zero
  refine ⟨?_, ?_⟩
  · change p.roots.card = 3
    rw [hset]
    simp [e₀₁, e₀₂, e₁₂]
  intro r hr
  change r ∈ p.roots at hr
  rw [hset] at hr
  simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h <;> subst r
  · have := h₀.1; linarith
  · have := h₁.1; linarith
  · have := h₂.1; linarith


private theorem sextic_root_complex_im_eq_zero (z : ℂ)
    (hz : aeval z (polynomial sexticCoefficients) = 0) : z.im = 0 := by
  let p := (tracePolynomial : ℝ[X])
  let u := z^2-z
  have hu : aeval u p = 0 := by
    have ht := trace_root_of_sextic_root hz
    simpa [p, u, tracePolynomial, map_ofNat] using ht
  have hcard : p.roots.card = p.natDegree :=
    tracePoly_real_roots.1.trans tracePolynomial_natDegree.symm
  have hp : (p.roots.map fun r => X - C r).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq tracePolynomial_monic hcard
  have hf := congrArg (fun q : ℝ[X] => aeval u q) hp
  rw [hu] at hf
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, aeval_X, aeval_C] at hf
  obtain ⟨r, hr, hre⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hf)
  have hru : u = (r : ℂ) := sub_eq_zero.mp hre
  have hIm : (z^2-z).im = 0 := by
    change u.im = 0
    rw [hru, Complex.ofReal_im]
  have hRe : -(1/4 : ℝ) < (z^2-z).re := by
    change -(1/4 : ℝ) < u.re
    rw [hru, Complex.ofReal_re]
    exact tracePoly_real_roots.2 r hr
  by_contra h
  rw [pow_two, Complex.sub_im, Complex.mul_im] at hIm
  have hzero : (2*z.re-1)*z.im = 0 := by linear_combination hIm
  have hhalf : z.re = 1/2 := by
    have hh := (mul_eq_zero.mp hzero).resolve_right h
    linarith
  rw [pow_two, Complex.sub_re, Complex.mul_re, hhalf] at hRe
  nlinarith [sq_nonneg z.im]

theorem quarticBase_isTotallyReal : NumberField.IsTotallyReal QuarticBase := by
  obtain ⟨θ, hθ, hθn⟩ := sextic_root_in_quarticBase
  have hθprim := sexticRoot_generates hθ hθn
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  let φ := w.embedding
  let ψ := ComplexEmbedding.conjugate φ
  have hr : aeval (φ θ) (polynomial sexticCoefficients) = 0 := by
    rw [← RingHom.toRatAlgHom_apply, aeval_algHom_apply, hθ, map_zero]
  have he : ψ θ = φ θ := Complex.conj_eq_iff_im.mpr (sextic_root_complex_im_eq_zero _ hr)
  have hi := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun _ => IsAlgClosed.splits _) θ).mp hθprim
  exact congrArg AlgHom.toRingHom (hi (show ψ.toRatAlgHom θ = φ.toRatAlgHom θ from he))

end
end MO404462Q1
