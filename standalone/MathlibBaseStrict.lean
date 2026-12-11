import OMAStatements.S_mo_404462
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units

section
open Polynomial
open scoped NumberField
namespace OMA.S_mo_404462
def target : Prop :=
  ∃ h : Irreducible definingPolynomial,
    letI : Fact (Irreducible definingPolynomial) := ⟨h⟩
    ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation (AdjoinRoot definingPolynomial) Z ∧
      Z (1 / 2) = 0 ∧ deriv Z (1 / 2) = 0 ∧
      iteratedDeriv 2 Z (1 / 2) ≠ 0

end OMA.S_mo_404462

end

section

/-! The ideal-indexed series in the problem agrees with Mathlib's norm-indexed series. -/

open Filter Ideal Asymptotics nonZeroDivisors
open scoped NumberField Topology

namespace MO404462Q1

variable (K : Type*) [Field K] [NumberField K]

abbrev NonzeroIdeal := {I : Ideal (𝓞 K) // I ≠ ⊥}

theorem norm_ne_zero (I : NonzeroIdeal K) : absNorm I.val ≠ 0 := by
  simpa [absNorm_eq_zero_iff] using I.property

-- The Mathlib name changed between the two toolchains used here.
private theorem finite_norm_fiber (n : ℕ) :
    Set.Finite {I : Ideal (𝓞 K) | absNorm I = n} := by
  exact finite_setOfPred_absNorm_eq n

theorem lseriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  classical
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / n)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine (show Tendsto _ _ (𝓝 (NumberField.dedekindZeta_residue K)) from h).congr fun n => ?_
    change (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm I.val ≤ (n : ℝ)} : ℝ) / n = _
    simp only [Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_norm_fiber K k)]
    simp [Set.coe_eq_subtype]
  exact_mod_cast LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hsum))
    (f := fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
    (fun _ => Nat.cast_nonneg _) zero_le_one hs

set_option maxHeartbeats 1000000 in
theorem hasSum_dedekindZeta_ideals {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal K => (absNorm I.val : ℂ) ^ (-s))
      (NumberField.dedekindZeta K s) := by
  classical
  let N : NonzeroIdeal K → ℕ := fun I => absNorm I.val
  let a : NonzeroIdeal K → ℂ := fun I => (N I : ℂ) ^ (-s)
  let c : ℕ → ℂ := fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  let e := Equiv.sigmaFiberEquiv N
  have hsum : LSeriesSummable c s := lseriesSummable_dedekindZeta K hs
  have hf (n : ℕ) :
      HasSum (fun i : {I // N I = n} => a i.val) (LSeries.term c s n) ∧
      HasSum (fun i : {I // N I = n} => ‖a i.val‖) ‖LSeries.term c s n‖ := by
    by_cases hn : n = 0
    · subst n
      have : IsEmpty {I // N I = 0} := ⟨fun i => norm_ne_zero K i.val i.property⟩
      simp [LSeries.term, hasSum_empty]
    · let eqv : {I // N I = n} ≃ {I : Ideal (𝓞 K) // absNorm I = n} :=
        { toFun := fun i => ⟨i.val.val, i.property⟩
          invFun := fun i => ⟨⟨i.val, fun h => hn (i.property.symm.trans (by simp [h]))⟩,
            i.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := finite_norm_fiber K n
      let fbase : Fintype {I : Ideal (𝓞 K) // absNorm I = n} := Fintype.ofFinite _
      let ftype : Fintype {I // N I = n} := Fintype.ofEquiv _ eqv.symm
      have hc : Fintype.card {I // N I = n} =
          Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
        Nat.card_eq_fintype_card.symm.trans (Nat.card_congr eqv)
      have hh (i : {I // N I = n}) : a i.val = (n : ℂ) ^ (-s) := by
        change (N i.val : ℂ) ^ (-s) = _
        rw [i.property]
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
      constructor
      · convert (hasSum_fintype (f := fun i : {I // N I = n} => a i.val)) using 1
        simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, c]
      · convert (hasSum_fintype (f := fun i : {I // N I = n} => ‖a i.val‖)) using 1
        simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, c,
          norm_mul, Complex.norm_natCast]
  have hsn : Summable (fun x : (Σ n, {I // N I = n}) => ‖a (e x)‖) := by
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr ⟨?_, ?_⟩
    · intro n
      exact (hf n).2.summable
    · refine hsum.norm.congr fun n => ?_
      exact (hf n).2.tsum_eq.symm
  exact e.hasSum_iff.mp (hsum.hasSum.sigma_of_hasSum (fun n => (hf n).1) hsn.of_norm)

theorem isContinuation_of_eq_dedekindZeta {Z : ℂ → ℂ}
    (hZ : AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ))
    (heq : ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) :
    OMA.S_mo_404462.IsDedekindZetaContinuation K Z :=
  ⟨hZ, fun s hs => heq s hs ▸ hasSum_dedekindZeta_ideals K hs⟩

theorem continuation_eqOn {Z W : ℂ → ℂ}
    (hZ : OMA.S_mo_404462.IsDedekindZetaContinuation K Z)
    (hW : OMA.S_mo_404462.IsDedekindZetaContinuation K W) :
    Set.EqOn Z W ({1}ᶜ : Set ℂ) := by
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have hne : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hop : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hr : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re := hop.mem_nhds (by norm_num)
  have he : Z =ᶠ[𝓝 (2 : ℂ)] W := hr.mono fun s hs => (hZ.2 s hs).unique (hW.2 s hs)
  exact hZ.1.eqOn_of_preconnected_of_frequently_eq hW.1 hc hne
    (he.filter_mono nhdsWithin_le_nhds).frequently

end MO404462Q1

end

section

/-! Recover the uncompleted zeta from a pole-cleared entire completion. -/

open Complex Filter NumberField NumberField.InfinitePlace
open scoped NumberField Topology

namespace MO404462Q1

variable (K : Type*) [Field K] [NumberField K]

noncomputable section

def gammaFactor (s : ℂ) : ℂ :=
  ((|discr K| : ℤ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

def reciprocalGammaFactor (s : ℂ) : ℂ :=
  ((|discr K| : ℤ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

private theorem discrAbs_ne_zero : ((|discr K| : ℤ) : ℂ) ≠ 0 := by
  exact_mod_cast abs_ne_zero.mpr (discr_ne_zero K)

theorem differentiable_reciprocalGammaFactor : Differentiable ℂ (reciprocalGammaFactor K) := by
  have hbase : Differentiable ℂ (fun s : ℂ => ((|discr K| : ℤ) : ℂ) ^ (-s / 2)) :=
    (differentiable_id.neg.div_const _).const_cpow (Or.inl (discrAbs_ne_zero K))
  exact (hbase.mul (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

theorem reciprocalGammaFactor_zero : reciprocalGammaFactor K 0 = 0 := by
  have hR : (Gammaℝ 0)⁻¹ = 0 := by simp [Gammaℝ_def]
  have hC : (Gammaℂ 0)⁻¹ = 0 := by simp [Gammaℂ_def]
  have hplaces : 0 < nrRealPlaces K + nrComplexPlaces K := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_pos
  rw [reciprocalGammaFactor, hR, hC]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h | h
  · have h' : 0 < nrComplexPlaces K := by omega
    simp [h'.ne']
  · simp [h.ne']

theorem reciprocalGammaFactor_mul_gammaFactor {s : ℂ} (hs : 0 < s.re) :
    reciprocalGammaFactor K s * gammaFactor K s = 1 := by
  have hR := Gammaℝ_ne_zero_of_re_pos hs
  have hC : Gammaℂ s ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))))) (Gamma_ne_zero_of_re_pos hs)
  have hd : ((|discr K| : ℤ) : ℂ) ^ (s / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (discrAbs_ne_zero K))
  simp only [gammaFactor, reciprocalGammaFactor, neg_div, cpow_neg, inv_pow]
  field_simp

/-- The value at zero is supplied by the derivative of the reciprocal factor,
which has a zero there. The entire input is normalized by (s(s-1)). -/
def zetaOfCompletion (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  dslope (reciprocalGammaFactor K) 0 s * F s / (s - 1)

theorem zetaOfCompletion_eq {F : ℂ → ℂ} {s : ℂ} (hs : s ≠ 0) :
    zetaOfCompletion K F s = reciprocalGammaFactor K s * F s / (s * (s - 1)) := by
  rw [zetaOfCompletion, dslope_of_ne _ hs, slope, reciprocalGammaFactor_zero K,
    vsub_eq_sub, sub_zero, sub_zero, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem analyticOnNhd_zetaOfCompletion {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    AnalyticOnNhd ℂ (zetaOfCompletion K F) ({1}ᶜ : Set ℂ) := by
  have hD : Differentiable ℂ (dslope (reciprocalGammaFactor K) 0) := by
    rw [← differentiableOn_univ]
    exact (differentiableOn_dslope (by simp)).mpr (differentiable_reciprocalGammaFactor K).differentiableOn
  intro s hs
  exact ((hD.analyticAt s).mul (hF.analyticAt s)).div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (by simpa using hs))

/-- An entire continuation of the pole-cleared completion on the right
half-plane gives the exact ideal-indexed analytic continuation in Q1. -/
theorem isContinuation_zetaOfCompletion {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hagrees : ∀ s : ℂ, 1 < s.re →
      F s = s * (s - 1) * gammaFactor K s * dedekindZeta K s) :
    OMA.S_mo_404462.IsDedekindZetaContinuation K (zetaOfCompletion K F) := by
  apply isContinuation_of_eq_dedekindZeta K (analyticOnNhd_zetaOfCompletion K hF)
  intro s hs
  have hs₀ : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs₁ : s - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    norm_num at hs
  have hG := reciprocalGammaFactor_mul_gammaFactor K (zero_lt_one.trans hs)
  rw [zetaOfCompletion_eq K hs₀, hagrees s hs]
  calc
    _ = (reciprocalGammaFactor K s * gammaFactor K s) * dedekindZeta K s := by
      field_simp
    _ = _ := by rw [hG, one_mul]

theorem zetaOfCompletion_order {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    analyticOrderAt (zetaOfCompletion K F) (1 / 2) = analyticOrderAt F (1 / 2) := by
  let center : ℂ := 1 / 2
  let G : ℂ → ℂ := fun s => reciprocalGammaFactor K s / (s * (s - 1))
  have hcenter₀ : center ≠ (0 : ℂ) := by norm_num [center]
  have hcenter₁ : center - 1 ≠ (0 : ℂ) := by norm_num [center]
  have ha : AnalyticAt ℂ G center := by
    exact ((differentiable_reciprocalGammaFactor K).analyticAt center).div
      (by fun_prop) (mul_ne_zero hcenter₀ hcenter₁)
  have hne : G center ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero hcenter₀ hcenter₁)
    exact left_ne_zero_of_mul_eq_one
      (reciprocalGammaFactor_mul_gammaFactor K (s := center) (by norm_num [center]))
  have heq : zetaOfCompletion K F =ᶠ[𝓝 center] G * F := by
    filter_upwards [eventually_ne_nhds hcenter₀] with s hs
    rw [zetaOfCompletion_eq K hs]
    change _ = reciprocalGammaFactor K s / (s * (s - 1)) * F s
    ring
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul ha (hF.analyticAt _),
    ha.analyticOrderAt_eq_zero.mpr hne, zero_add]

end
end MO404462Q1

end

section

/-! A standalone certificate and final analytic-order argument for MO404462 Q1.
The concrete zeta continuation, Artin factorization and paired analytic identity
are supplied by the caller, not introduced as axioms. -/
namespace MO404462Final
open Real
open scoped BigOperators Topology
noncomputable section

def secondKernel (a t : ℝ) : ℝ :=
  a / (a^2 + t^2) + (a^2 - t^2) / (a^2 + t^2)^2

theorem secondKernel_pair_nonneg (x t : ℝ) (hx : x^2 ≤ 1/4) :
    0 ≤ secondKernel (1+x) t + secondKernel (1-x) t := by
  have hxp : 0 < 1+x := by nlinarith
  have hxm : 0 < 1-x := by nlinarith
  have hA : 0 < (1+x)^2+t^2 := by positivity
  have hB : 0 < (1-x)^2+t^2 := by positivity
  have hpoly : 0 ≤ 4*(t^2)^2 + (8-24*x^2)*t^2 + 4*(1-x^2)^2 := by
    have h : 0 ≤ 8-24*x^2 := by linarith
    positivity
  have heq : secondKernel (1+x) t + secondKernel (1-x) t =
      (4*(t^2)^2 + (8-24*x^2)*t^2 + 4*(1-x^2)^2) /
        (((1+x)^2+t^2)^2 * ((1-x)^2+t^2)^2) := by
    unfold secondKernel
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  rw [heq]
  exact div_nonneg hpoly (by positivity)

def weight : ℝ := (2/3) + (14949/10000)*(2/3)^2 + (4821/2500)*(2/3)^3 +
  (407/250)*(2/3)^4 + (6393/5000)*(2/3)^5

def eulerPoly (x : ℝ) : ℝ :=
  1 + (14949/10000)*x + (4821/5000)*x^2 + (407/1500)*x^3 + (6393/120000)*x^4

def primePart (p : ℕ) (x : ℝ) : ℝ :=
  8 * (3*x) * (eulerPoly (3*x)/(p:ℝ)^6 + eulerPoly (6*x)/(p:ℝ)^12 +
    eulerPoly (9*x)/(p:ℝ)^18)

private theorem primePart_mono (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    primePart p x ≤ primePart p y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold primePart eulerPoly
  gcongr

private theorem log163_upper : log 163 < 5.09376 := by
  have h := Real.log_div_le_sum_range_add (x := (35/291 : ℝ))
    (by norm_num) (by norm_num) 4
  have hr : (1 + (35/291 : ℝ)) / (1 - 35/291) = 163/128 := by norm_num
  rw [hr, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
    norm_num
  rw [h128] at h
  linarith [Real.log_two_lt_d9]

private theorem logPi_lower : 1.14472 < log π := by
  have h := Real.sum_range_le_log_div (x := (141592/6141592 : ℝ))
    (by norm_num) (by norm_num) 2
  have hr : (1 + (141592/6141592 : ℝ))/(1-141592/6141592) = 3.141592/3 := by norm_num
  rw [hr, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  have hp : Real.log 3.141592 < Real.log π :=
    Real.strictMonoOn_log (by norm_num) (by simpa using Real.pi_pos) Real.pi_gt_d6
  linarith [Real.log_three_gt_d9]

set_option maxHeartbeats 3000000 in
private theorem gamma_lower : 0.573 < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 128
  unfold Real.eulerMascheroniSeq at h
  have hH : (5.4331 : ℝ) < (harmonic 128 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have h129 : Real.log (128 + 1 : ℝ) ≤ 7 * Real.log 2 + 1/128 := by
    rw [show (128 + 1 : ℝ) = (2^7)*(129/128) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have hl := Real.log_le_sub_one_of_pos (x := (129/128 : ℝ)) (by norm_num)
    linarith
  have h128' : (((128 : ℕ) : ℝ) + 1) = (128 + 1 : ℝ) := by norm_num
  rw [h128'] at h
  norm_num at h h129
  linarith only [h, hH, h129, Real.log_two_lt_d9]

def zetaInteger (r : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^r

private theorem zetaInteger_ge_partial (r N : ℕ) (hr : 1 < r) :
    (∑ n ∈ Finset.range N, 1/(n:ℝ)^r) ≤ zetaInteger r := by
  exact Summable.sum_le_tsum _ (fun i _ => by positivity)
    (summable_one_div_nat_pow.mpr hr)

private theorem zetaThree_lower : (1.2012:ℝ) ≤ zetaInteger 3 := by
  refine le_trans ?_ (zetaInteger_ge_partial 3 25 (by decide))
  norm_num [Finset.sum_range_succ]

private theorem zetaFive_lower : (1.0368:ℝ) ≤ zetaInteger 5 := by
  refine le_trans ?_ (zetaInteger_ge_partial 5 9 (by decide))
  norm_num [Finset.sum_range_succ]

def arch : ℝ :=
  (3/2 + 8*log 163 + 12*(1-eulerMascheroniConstant-log 2-log π)) +
  (14949/10000)*(5/4-12*(π^2/6-1)) +
  (4821/2500)*(9/8-12*(zetaInteger 3-1)) +
  (407/250)*(17/16-12*(π^4/90-1)) +
  (6393/5000)*(33/32-12*(zetaInteger 5-1))

theorem numeric_lt_four :
    arch - primePart 2 (log 2) - primePart 3 (log 3) < 4*weight := by
  have hpi2 : (3.141592:ℝ)^2 ≤ π^2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
  have hpi4 : (3.141592:ℝ)^4 ≤ π^4 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 4
  have hl2 : (0.693147:ℝ) < log 2 := (by norm_num : (0.693147:ℝ) < 0.6931471803).trans log_two_gt_d9
  have hl3 : (1.098612:ℝ) < log 3 := (by norm_num : (1.098612:ℝ) < 1.0986122885).trans log_three_gt_d9
  have he2 : (3.29:ℝ) ≤ primePart 2 (log 2) :=
    le_trans (by norm_num [primePart, eulerPoly]) (primePart_mono 2 (x := 0.693147) (by norm_num) hl2.le)
  have he3 : (1.18:ℝ) ≤ primePart 3 (log 3) :=
    le_trans (by norm_num [primePart, eulerPoly]) (primePart_mono 3 (x := 1.098612) (by norm_num) hl3.le)
  unfold arch weight
  linarith only [log163_upper, logPi_lower, gamma_lower, hl2, hpi2, hpi4,
    zetaThree_lower, zetaFive_lower, he2, he3]

theorem order_lt_four (m : ℕ) (h : (m:ℝ)*weight ≤
    arch - primePart 2 (log 2) - primePart 3 (log 3)) : m < 4 := by
  have hw : 0 < weight := by norm_num [weight]
  have hr : (m:ℝ) < 4 := lt_of_mul_lt_mul_right (h.trans_lt numeric_lt_four) hw.le
  exact_mod_cast hr

abbrev center : ℂ := 1/2

theorem twice_order_le_of_factorization {Z L R : ℂ → ℂ} {m n : ℕ}
    (hL : AnalyticAt ℂ L center) (hR : AnalyticAt ℂ R center)
    (hZ : Z =ᶠ[𝓝 center] (L^2)*R)
    (hm : analyticOrderAt Z center = (m : ℕ∞))
    (hn : analyticOrderAt L center = (n : ℕ∞)) : 2*n ≤ m := by
  rw [analyticOrderAt_congr hZ, analyticOrderAt_mul (hL.pow 2) hR,
    analyticOrderAt_pow hL, hn, two_nsmul] at hm
  have h : (n : ℕ∞) + (n : ℕ∞) ≤ (m : ℕ∞) := by
    rw [← hm]
    exact le_add_of_nonneg_right bot_le
  have hh : n+n ≤ m := by exact_mod_cast h
  omega

/-- Conditional endpoint: hbound is the Hadamard/Euler bridge for the actual
zeta continuation, and hmEven and hnPos come from its and Artin's functional equations. -/
theorem final_of_bridge {Z L R : ℂ → ℂ} {m n : ℕ}
    (hL : AnalyticAt ℂ L center) (hR : AnalyticAt ℂ R center)
    (hZ : Z =ᶠ[𝓝 center] (L^2)*R)
    (hm : analyticOrderAt Z center = (m : ℕ∞))
    (hn : analyticOrderAt L center = (n : ℕ∞))
    (hmEven : Even m) (hnPos : 0 < n)
    (hbound : (m:ℝ)*weight ≤ arch - primePart 2 (log 2) - primePart 3 (log 3)) :
    analyticOrderAt Z center = 2 ∧ deriv L center ≠ 0 := by
  have hlt := order_lt_four m hbound
  have hle := twice_order_le_of_factorization hL hR hZ hm hn
  obtain ⟨k, hk⟩ := hmEven
  have hmeq : m = 2 := by omega
  have hneq : n = 1 := by omega
  have h1 : analyticOrderAt L center = 1 := by simpa [hneq] using hn
  have hd := analyticOrderAt_deriv_of_pos hL (n := 0) (by simpa using h1)
  rw [Nat.cast_zero] at hd
  exact ⟨by simpa [hmeq] using hm, hL.deriv.analyticOrderAt_eq_zero.mp hd⟩

/-- The derivative-shaped conclusion appearing in the upstream Q1 statement. -/
theorem double_zero_derivatives {Z : ℂ → ℂ} (hZ : AnalyticAt ℂ Z center)
    (horder : analyticOrderAt Z center = 2) :
    Z center = 0 ∧ deriv Z center = 0 ∧ iteratedDeriv 2 Z center ≠ 0 := by
  have h : analyticOrderAt Z center = ((2 : ℕ) : ℕ∞) := by exact horder
  obtain ⟨hlo, hhi⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hZ).mp h
  exact ⟨by simpa using hlo 0 (by decide), by simpa using hlo 1 (by decide), hhi⟩

/-- The archived, weaker route still proves Artin simplicity: equality of
the Dedekind and twice-Artin orders is not required. -/
theorem artin_simple_of_second_order {m n : ℕ} {B S : ℝ}
    (hB : B < 15.03) (hS : 3.25 < S)
    (hC : (m:ℝ) ≤ (B-S)/2) (hmn : 2*n ≤ m) (hn : Odd n) : n = 1 := by
  have hr : (m:ℝ) < 6 := by linarith
  have hm : m < 6 := by exact_mod_cast hr
  obtain ⟨k,hk⟩ := hn
  omega


end
end MO404462Final

namespace MO404462Final
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- Numerator of the paired order-five kernel after clearing positive
denominators, with X the square of the horizontal displacement. The
polynomial and its positive Bernstein decompositions are checked by ring. -/
def p5 (X Y : ℝ) : ℝ :=
    (20854457502381/1310720000:ℝ)*X^0*Y^0 +
    (11714079386187/327680000:ℝ)*X^0*Y^1 +
    (134323307073/4096000:ℝ)*X^0*Y^2 +
    (80949034071/5120000:ℝ)*X^0*Y^3 +
    (11150990307/2560000:ℝ)*X^0*Y^4 +
    (464265837/640000:ℝ)*X^0*Y^5 +
    (6124977/80000:ℝ)*X^0*Y^6 +
    (11511/4000:ℝ)*X^0*Y^7 +
    (-8779/20000:ℝ)*X^0*Y^8 +
    (51/5000:ℝ)*X^0*Y^9 +
    (-11714079386187/327680000:ℝ)*X^1*Y^0 +
    (-388717736481/2048000:ℝ)*X^1*Y^1 +
    (-212142566997/1024000:ℝ)*X^1*Y^2 +
    (-53828274519/640000:ℝ)*X^1*Y^3 +
    (-1575745893/128000:ℝ)*X^1*Y^4 +
    (-21611691/40000:ℝ)*X^1*Y^5 +
    (-492237/4000:ℝ)*X^1*Y^6 +
    (459/500:ℝ)*X^1*Y^7 +
    (357/5000:ℝ)*X^1*Y^8 +
    (134323307073/4096000:ℝ)*X^2*Y^0 +
    (212142566997/1024000:ℝ)*X^2*Y^1 +
    (56440011789/256000:ℝ)*X^2*Y^2 +
    (3686302953/64000:ℝ)*X^2*Y^3 +
    (-31701213/16000:ℝ)*X^2*Y^4 +
    (-1545777/4000:ℝ)*X^2*Y^5 +
    (14287/1000:ℝ)*X^2*Y^6 +
    (51/250:ℝ)*X^2*Y^7 +
    (-80949034071/5120000:ℝ)*X^3*Y^0 +
    (-53828274519/640000:ℝ)*X^3*Y^1 +
    (-3686302953/64000:ℝ)*X^3*Y^2 +
    (-54578853/20000:ℝ)*X^3*Y^3 +
    (-1042029/4000:ℝ)*X^3*Y^4 +
    (104657/2500:ℝ)*X^3*Y^5 +
    (357/1250:ℝ)*X^3*Y^6 +
    (11150990307/2560000:ℝ)*X^4*Y^0 +
    (1575745893/128000:ℝ)*X^4*Y^1 +
    (-31701213/16000:ℝ)*X^4*Y^2 +
    (1042029/4000:ℝ)*X^4*Y^3 +
    (115731/2000:ℝ)*X^4*Y^4 +
    (357/2500:ℝ)*X^4*Y^5 +
    (-464265837/640000:ℝ)*X^5*Y^0 +
    (-21611691/40000:ℝ)*X^5*Y^1 +
    (1545777/4000:ℝ)*X^5*Y^2 +
    (104657/2500:ℝ)*X^5*Y^3 +
    (-357/2500:ℝ)*X^5*Y^4 +
    (6124977/80000:ℝ)*X^6*Y^0 +
    (492237/4000:ℝ)*X^6*Y^1 +
    (14287/1000:ℝ)*X^6*Y^2 +
    (-357/1250:ℝ)*X^6*Y^3 +
    (-11511/4000:ℝ)*X^7*Y^0 +
    (459/500:ℝ)*X^7*Y^1 +
    (-51/250:ℝ)*X^7*Y^2 +
    (-8779/20000:ℝ)*X^8*Y^0 +
    (-357/5000:ℝ)*X^8*Y^1 +
    (-51/5000:ℝ)*X^9*Y^0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

private def lower (y : ℝ) : ℝ :=
    (5495284/625:ℝ)*(y)^0 +
    (-2598/125:ℝ)*(y)^1 +
    (-3063439/500:ℝ)*(y)^2 +
    (-4144969/2500:ℝ)*(y)^3 +
    (2301099/2000:ℝ)*(y)^4 +
    (2834221/5000:ℝ)*(y)^5 +
    (116737/2500:ℝ)*(y)^6 +
    (11511/4000:ℝ)*(y)^7 +
    (-8779/20000:ℝ)*(y)^8 +
    (51/5000:ℝ)*(y)^9
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

private def compact (z : ℝ) : ℝ :=
    (5495284/625:ℝ)*(z)^0*(1-(z))^9 +
    (-2598/125:ℝ)*(z)^1*(1-(z))^8 +
    (-3063439/500:ℝ)*(z)^2*(1-(z))^7 +
    (-4144969/2500:ℝ)*(z)^3*(1-(z))^6 +
    (2301099/2000:ℝ)*(z)^4*(1-(z))^5 +
    (2834221/5000:ℝ)*(z)^5*(1-(z))^4 +
    (116737/2500:ℝ)*(z)^6*(1-(z))^3 +
    (11511/4000:ℝ)*(z)^7*(1-(z))^2 +
    (-8779/20000:ℝ)*(z)^8*(1-(z))^1 +
    (51/5000:ℝ)*(z)^9*(1-(z))^0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

private theorem compact_0 (z : ℝ) (ha : (0:ℝ) ≤ z) (hb : z ≤ (1/4:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (0:ℝ)) / (1/4:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (5495284/625:ℝ)*(u)^0*(1-(u))^9 +
    (74179839/1250:ℝ)*(u)^1*(1-(u))^8 +
    (7105323829/40000:ℝ)*(u)^2*(1-(u))^7 +
    (3094644779/10000:ℝ)*(u)^3*(1-(u))^6 +
    (885176910291/2560000:ℝ)*(u)^4*(1-(u))^5 +
    (2630936205899/10240000:ℝ)*(u)^5*(1-(u))^4 +
    (2599886474063/20480000:ℝ)*(u)^6*(1-(u))^3 +
    (13177700890551/327680000:ℝ)*(u)^7*(1-(u))^2 +
    (9713353359101/1310720000:ℝ)*(u)^8*(1-(u))^1 +
    (793220721231/1310720000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_1 (z : ℝ) (ha : (1/4:ℝ) ≤ z) (hb : z ≤ (1/2:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (1/4:ℝ)) / (1/4:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (793220721231/1310720000:ℝ)*(u)^0*(1-(u))^9 +
    (4564619623057/1310720000:ℝ)*(u)^1*(1-(u))^8 +
    (2880233418463/327680000:ℝ)*(u)^2*(1-(u))^7 +
    (2088407997343/163840000:ℝ)*(u)^3*(1-(u))^6 +
    (956574414017/81920000:ℝ)*(u)^4*(1-(u))^5 +
    (715538149/102400:ℝ)*(u)^5*(1-(u))^4 +
    (55748568469/20480000:ℝ)*(u)^6*(1-(u))^3 +
    (6788456849/10240000:ℝ)*(u)^7*(1-(u))^2 +
    (116713279/1280000:ℝ)*(u)^8*(1-(u))^1 +
    (27533423/5120000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_2 (z : ℝ) (ha : (1/2:ℝ) ≤ z) (hb : z ≤ (11/20:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (1/2:ℝ)) / (1/20:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (27533423/5120000:ℝ)*(u)^0*(1-(u))^9 +
    (509975863/12800000:ℝ)*(u)^1*(1-(u))^8 +
    (33337190129/256000000:ℝ)*(u)^2*(1-(u))^7 +
    (630395750783/2560000000:ℝ)*(u)^3*(1-(u))^6 +
    (949119031223/3200000000:ℝ)*(u)^4*(1-(u))^5 +
    (60344061412111/256000000000:ℝ)*(u)^5*(1-(u))^4 +
    (316038173817199/2560000000000:ℝ)*(u)^6*(1-(u))^3 +
    (210066800545849/5120000000000:ℝ)*(u)^7*(1-(u))^2 +
    (4014157283058529/512000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (1677860199000039/2560000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_3 (z : ℝ) (ha : (11/20:ℝ) ≤ z) (hb : z ≤ (23/40:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (11/20:ℝ)) / (1/40:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (1677860199000039/2560000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (3153929869713551/640000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (20870153847739207/1280000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (159302996648139353/5120000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (771639134033088647/20480000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (613772094425983613/20480000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (79992807533114767/5120000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (420667700794409827/81920000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (631285393434117491/655360000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (25705821085216073/327680000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_4 (z : ℝ) (ha : (23/40:ℝ) ≤ z) (hb : z ≤ (47/80:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (23/40:ℝ)) / (1/80:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (25705821085216073/327680000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (756828945167550451/1310720000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (608983028394559267/327680000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (4487694916591165039/1310720000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (10397636796381886639/2621440000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (31311868035886844077/10485760000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (7637158934315357303/5242880000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (9307688966542750291/20971520000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (6483241847099682097/83886080000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (2029121765446424619/335544320000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_5 (z : ℝ) (ha : (47/80:ℝ) ≤ z) (hb : z ≤ (3/5:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (47/80:ℝ)) / (1/80:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (2029121765446424619/335544320000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (5295612194818457377/167772160000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (818408733580921737/10485760000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (107854757009244067/655360000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (14516085908813807/40960000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (1504150445258073/2560000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (100101284480423/160000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (3998541132913/10000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (87652043433/625000000000:ℝ)*(u)^8*(1-(u))^1 +
    (406625609/19531250000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_6 (z : ℝ) (ha : (3/5:ℝ) ≤ z) (hb : z ≤ (5/8:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (3/5:ℝ)) / (1/40:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (406625609/19531250000:ℝ)*(u)^0*(1-(u))^9 +
    (17602043931/62500000000:ℝ)*(u)^1*(1-(u))^8 +
    (161317042009/100000000000:ℝ)*(u)^2*(1-(u))^7 +
    (818894365781/160000000000:ℝ)*(u)^3*(1-(u))^6 +
    (2556139618233/256000000000:ℝ)*(u)^4*(1-(u))^5 +
    (1025870591617/81920000000:ℝ)*(u)^5*(1-(u))^4 +
    (6662123028523/655360000000:ℝ)*(u)^6*(1-(u))^3 +
    (5429510805099/1048576000000:ℝ)*(u)^7*(1-(u))^2 +
    (2529938566609/1677721600000:ℝ)*(u)^8*(1-(u))^1 +
    (4024897443/20971520000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_7 (z : ℝ) (ha : (5/8:ℝ) ≤ z) (hb : z ≤ (7/10:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (5/8:ℝ)) / (3/40:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (4024897443/20971520000:ℝ)*(u)^0*(1-(u))^9 +
    (4001888936013/1677721600000:ℝ)*(u)^1*(1-(u))^8 +
    (12986329607751/1048576000000:ℝ)*(u)^2*(1-(u))^7 +
    (46471305974493/1310720000000:ℝ)*(u)^3*(1-(u))^6 +
    (20419242654111/327680000000:ℝ)*(u)^4*(1-(u))^5 +
    (72054756955149/1024000000000:ℝ)*(u)^5*(1-(u))^4 +
    (131614904853669/2560000000000:ℝ)*(u)^6*(1-(u))^3 +
    (75403321439979/3200000000000:ℝ)*(u)^7*(1-(u))^2 +
    (24690830382489/4000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (7063978131951/10000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_8 (z : ℝ) (ha : (7/10:ℝ) ≤ z) (hb : z ≤ (17/20:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (7/10:ℝ)) / (3/20:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (7063978131951/10000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (8409157206279/1250000000000:ℝ)*(u)^1*(1-(u))^8 +
    (536741573706363/20000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (2364248890584237/40000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (3191207276314689/40000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (11021851489177713/160000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (12237983567000157/320000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (8456834820966663/640000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (6618830993331549/2560000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (559929720688803/2560000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_9 (z : ℝ) (ha : (17/20:ℝ) ≤ z) (hb : z ≤ (19/20:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (17/20:ℝ)) / (1/10:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (559929720688803/2560000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (3986391814777679/2560000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (3048322952468483/640000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (5236066926125779/640000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (11067343372288349/1280000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (7398568916076473/1280000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (1544011001946407/640000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (380740881794831/640000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (197549045012987/2560000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (10727722486711/2560000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in


private theorem compact_10 (z : ℝ) (ha : (19/20:ℝ) ≤ z) (hb : z ≤ (1:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (19/20:ℝ)) / (1/20:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (10727722486711/2560000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (9209946212821/512000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (128784266281/5120000000000:ℝ)*(u)^2*(1-(u))^7 +
    (22144082473/1280000000000:ℝ)*(u)^3*(1-(u))^6 +
    (3533487451/64000000000:ℝ)*(u)^4*(1-(u))^5 +
    (531847451/3200000000:ℝ)*(u)^5*(1-(u))^4 +
    (37386403/160000000:ℝ)*(u)^6*(1-(u))^3 +
    (1374331/8000000:ℝ)*(u)^7*(1-(u))^2 +
    (5221/80000:ℝ)*(u)^8*(1-(u))^1 +
    (51/5000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

private theorem compact_nonneg (z : ℝ) (ha : 0 ≤ z) (hb : z ≤ 1) :
    0 ≤ compact z := by
  by_cases h0 : z ≤ (1/4:ℝ)
  · exact compact_0 z (by linarith) h0
  by_cases h1 : z ≤ (1/2:ℝ)
  · exact compact_1 z (by linarith) h1
  by_cases h2 : z ≤ (11/20:ℝ)
  · exact compact_2 z (by linarith) h2
  by_cases h3 : z ≤ (23/40:ℝ)
  · exact compact_3 z (by linarith) h3
  by_cases h4 : z ≤ (47/80:ℝ)
  · exact compact_4 z (by linarith) h4
  by_cases h5 : z ≤ (3/5:ℝ)
  · exact compact_5 z (by linarith) h5
  by_cases h6 : z ≤ (5/8:ℝ)
  · exact compact_6 z (by linarith) h6
  by_cases h7 : z ≤ (7/10:ℝ)
  · exact compact_7 z (by linarith) h7
  by_cases h8 : z ≤ (17/20:ℝ)
  · exact compact_8 z (by linarith) h8
  by_cases h9 : z ≤ (19/20:ℝ)
  · exact compact_9 z (by linarith) h9
  exact compact_10 z (by linarith) (by linarith)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

private theorem lower_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ lower y := by
  have h1 : 0 < 1+y := by linarith
  have h1n : 1+y ≠ 0 := ne_of_gt h1
  have hz0 : 0 ≤ y/(1+y) := div_nonneg hy h1.le
  have hz1 : y/(1+y) ≤ 1 := (div_le_iff₀ h1).2 (by linarith)
  have hs : 1 - y/(1+y) = 1/(1+y) := by field_simp; ring
  have h : compact (y/(1+y)) = lower y / (1+y)^9 := by
    unfold compact lower
    rw [hs]
    simp only [div_pow, one_pow, div_mul_div_comm, mul_one]
    field_simp [h1n]
  have hc := compact_nonneg _ hz0 hz1
  rw [h] at hc
  have hd : 0 < (1+y)^9 := by positivity
  exact (div_le_div_iff_of_pos_right hd).mp (by simpa using hc)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

theorem p5_nonneg (X Y : ℝ) (hX : 0 ≤ X) (hX' : X ≤ 1/4) (hY : 0 ≤ Y) :
    0 ≤ p5 X Y := by
  have hx : 0 ≤ 4*X := by positivity
  have hx' : 0 ≤ 1-4*X := by linarith
  have hp : p5 X Y = lower Y + (
    Y^0*((9330011671213/1310720000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (7225602565473/131072000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (15303390700977/81920000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (7409503506603/20480000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (2242532574531/5120000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (217224544833/640000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (6576606969/40000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (56898657/1250:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (6892991/1250:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^1*((11720889887307/327680000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (89939299526523/327680000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (18862825725567/20480000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (564902557479/320000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (86579534313/40960:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (259053458013/160000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (123960540357/160000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (4234937931/20000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (63267981/2500:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^2*((159418999361/4096000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (305657106813/1024000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (4098383452809/4096000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (3921298924989/2048000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (2342475224073/1024000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (111824424027/64000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (53321495833/64000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (3627851991/16000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (21570399/800:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^3*((89437930583/5120000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (697284826209/5120000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (2376944623449/5120000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (4627205083851/5120000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (1406542408767/1280000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (136721105201/160000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (66400283429/160000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (2301650637/20000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (279010081/20000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^4*((8205583587/2560000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (32985761409/1280000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (116027080641/1280000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (29152193193/160000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (585975484107/2560000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (47114363343/256000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (5919053151/64000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (424930059/16000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (13346409/4000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^5*((101485549/640000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (826923177/640000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (1473223941/320000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (2998245481/320000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (1524811869/128000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (6201164949/640000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (393890189/80000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (14291253/10000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (3628281/20000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^6*((2389393/80000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (2380419/10000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (66400103/80000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (66148117/40000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (32947887/16000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (32821537/20000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (65390017/80000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (9305229/40000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (579311/20000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^7*((459/2000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (1479/800:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (26061/4000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (52479/4000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (13209/800:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (53193/4000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (1071/160:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (7701/4000:ℝ)*(4*X)^8*(1-(4*X))^1 +
    (969/4000:ℝ)*(4*X)^9*(1-(4*X))^0) +
    Y^8*((357/20000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (357/2500:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (2499/5000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (2499/2500:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (2499/2000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (2499/2500:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (2499/5000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (357/2500:ℝ)*(4*X)^8*(1-(4*X))^1 +
    (357/20000:ℝ)*(4*X)^9*(1-(4*X))^0) +
    Y^9*(0)) := by
    unfold p5 lower
    ring
  rw [hp]
  have h := lower_nonneg Y hY
  positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

def numerator5 (a Y : ℝ) : ℝ :=
    let D := a^2 + Y
    a*D^4 + (14949/10000)*(a^2-Y)*D^3 +
    (4821/2500)*(a^3-3*a*Y)*D^2 +
    (407/250)*(a^4-6*a^2*Y+Y^2)*D +
    (6393/5000)*(a^5-10*a^3*Y+5*a*Y^2)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

def fifthKernel (a Y : ℝ) : ℝ := numerator5 a Y / (a^2+Y)^5
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

theorem fifthKernel_pair_nonneg (x Y : ℝ) (hx : x^2 ≤ 1/4) (hY : 0 ≤ Y) :
    0 ≤ fifthKernel (3/2+x) Y + fifthKernel (3/2-x) Y := by
  let a : ℝ := 3/2+x
  let b : ℝ := 3/2-x
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hb : 0 < b := by dsimp [b]; nlinarith
  have hA : 0 < a^2+Y := by positivity
  have hB : 0 < b^2+Y := by positivity
  have hN : numerator5 a Y*(b^2+Y)^5 + (a^2+Y)^5*numerator5 b Y =
      p5 (x^2) Y := by
    dsimp [a,b,numerator5,p5]
    ring
  change 0 ≤ numerator5 a Y/(a^2+Y)^5 + numerator5 b Y/(b^2+Y)^5
  rw [div_add_div _ _ (pow_ne_zero _ (ne_of_gt hA)) (pow_ne_zero _ (ne_of_gt hB)), hN]
  exact div_nonneg (p5_nonneg _ _ (sq_nonneg x) hx hY) (by positivity)

end
end MO404462Final

namespace MO404462Final
open Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

theorem fifthKernel_center : fifthKernel (3/2) 0 = weight := by
  norm_num [fifthKernel, numerator5, weight]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- An explicit interface for the analytic proof. The hypothesis is the
Hadamard/Euler identity, already grouped by reflection, with a nonnegative
Euler tail. The nonnegativity of the zero sum is proved here, not assumed. -/
theorem bound_of_paired_identity {ι : Type*} {m : ℕ} (x y : ι → ℝ)
    (hx : ∀ i, (x i)^2 ≤ 1/4) (hy : ∀ i, 0 ≤ y i)
    (tail : ℝ) (htail : 0 ≤ tail)
    (hidentity : (m:ℝ)*weight + (∑' i : ι, (fifthKernel (3/2+x i) (y i) +
      fifthKernel (3/2-x i) (y i))) =
      arch - primePart 2 (log 2) - primePart 3 (log 3) - tail) :
    (m:ℝ)*weight ≤ arch - primePart 2 (log 2) - primePart 3 (log 3) := by
  have hs : 0 ≤ (∑' i : ι, (fifthKernel (3/2+x i) (y i) +
      fifthKernel (3/2-x i) (y i))) :=
    tsum_nonneg fun i => fifthKernel_pair_nonneg (x i) (y i) (hx i) (hy i)
  linarith only [hs, htail, hidentity]

end
end MO404462Final

namespace MO404462Final
open scoped Topology
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

theorem order_even_of_reflection {F : ℂ → ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F center)
    (hm : analyticOrderAt F center = (m : ℕ∞))
    (hFE : F =ᶠ[𝓝 center] (fun s => F (1-s))) : Even m := by
  obtain he | ho := Nat.even_or_odd m
  · exact he
  · exfalso
    have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp hm).2
    have hd := Filter.EventuallyEq.iteratedDeriv_eq m hFE
    rw [iteratedDeriv_comp_const_sub] at hd
    have hc : 1-center = center := by norm_num [center]
    simp only [hc, ho.neg_one_pow, smul_eq_mul, neg_one_mul] at hd
    exact hnz (CharZero.eq_neg_self_iff.mp hd)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in

theorem order_odd_of_negative_reflection {F : ℂ → ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F center)
    (hm : analyticOrderAt F center = (m : ℕ∞))
    (hFE : F =ᶠ[𝓝 center] (fun s => -F (1-s))) : Odd m := by
  obtain he | ho := Nat.even_or_odd m
  · exfalso
    have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp hm).2
    have hd := Filter.EventuallyEq.iteratedDeriv_eq m hFE
    have hc : 1-center = center := by norm_num [center]
    rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_const_sub] at hd
    simp only [hc, he.neg_one_pow, one_smul] at hd
    exact hnz (CharZero.eq_neg_self_iff.mp hd)
  · exact ho

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- Removing a locally nonvanishing completion factor does not change the order. -/
theorem order_completion_eq {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F center) (hG : AnalyticAt ℂ G center) (hG₀ : G center ≠ 0) :
    analyticOrderAt (G*F) center = analyticOrderAt F center := by
  rw [analyticOrderAt_mul hG hF, hG.analyticOrderAt_eq_zero.mpr hG₀, zero_add]

end MO404462Final

end

section

/-! The fifth-order certificate in terms of complex zeros and prime-ideal norms. -/

open Filter
open scoped Topology

namespace MO404462Q1

open MO404462Final

noncomputable section

/-- The normalized differential operator applied to a logarithmic derivative at 2. -/
def jet (g : ℂ → ℂ) : ℂ :=
  g 2 - (14949 / 10000) * iteratedDeriv 1 g 2 +
    (4821 / 5000) * iteratedDeriv 2 g 2 -
    (407 / 1500) * iteratedDeriv 3 g 2 +
    (6393 / 120000) * iteratedDeriv 4 g 2

theorem jet_congr {g h : ℂ → ℂ} (he : g =ᶠ[𝓝 (2 : ℂ)] h) :
    jet g = jet h := by
  simp only [jet, he.eq_of_nhds, he.iteratedDeriv_eq]

theorem jet_add {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g 2) (hh : AnalyticAt ℂ h 2) :
    jet (g + h) = jet g + jet h := by
  simp only [jet, Pi.add_apply, iteratedDeriv_add hg.contDiffAt hh.contDiffAt]
  ring

theorem jet_neg (g : ℂ → ℂ) : jet (-g) = -jet g := by
  simp only [jet, Pi.neg_apply, iteratedDeriv_neg]
  ring

theorem jet_re (g : ℂ → ℂ) :
    (jet g).re = (g 2).re - (14949 / 10000) * (iteratedDeriv 1 g 2).re +
      (4821 / 5000) * (iteratedDeriv 2 g 2).re -
      (407 / 1500) * (iteratedDeriv 3 g 2).re +
      (6393 / 120000) * (iteratedDeriv 4 g 2).re := by
  simp only [jet, Complex.add_re, Complex.sub_re, Complex.mul_re]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- A zero's contribution before taking real parts. -/
def zeroTerm (ρ : ℂ) : ℂ :=
  (2 - ρ)⁻¹ + (14949 / 10000) * ((2 - ρ)⁻¹)^2 +
    (4821 / 2500) * ((2 - ρ)⁻¹)^3 +
    (407 / 250) * ((2 - ρ)⁻¹)^4 +
    (6393 / 5000) * ((2 - ρ)⁻¹)^5

theorem iteratedDeriv_inv_sub_two (n : ℕ) (ρ : ℂ) :
    iteratedDeriv n (fun s => (s - ρ)⁻¹) 2 =
      (-1 : ℂ)^n * n.factorial * (2 - ρ) ^ (-1 - (n : ℤ)) := by
  rw [iteratedDeriv_eq_iterate]
  simpa only [one_mul, one_pow, mul_one] using
    congrFun (iter_deriv_inv_linear_sub n (1 : ℂ) ρ) 2

theorem jet_inv_sub (ρ : ℂ) : jet (fun s => (s - ρ)⁻¹) = zeroTerm ρ := by
  simp only [jet, zeroTerm, iteratedDeriv_inv_sub_two]
  norm_num [zpow_neg, inv_pow]
  ring

/-- Assemble the real fifth-order expression from five unconditional sums.
The zeroth derivative may use a separate convergence argument. -/
theorem hasSum_jet_re {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ n : ℕ, n ≤ 4 →
      HasSum (fun i => (iteratedDeriv n (f i) 2).re) (iteratedDeriv n g 2).re) :
    HasSum (fun i => (jet (f i)).re) (jet g).re := by
  simp only [jet_re]
  have h0 := h 0 (by decide)
  simp only [iteratedDeriv_zero] at h0
  exact (((h0.sub ((h 1 (by decide)).mul_left (14949 / 10000))).add
    ((h 2 (by decide)).mul_left (4821 / 5000))).sub
    ((h 3 (by decide)).mul_left (407 / 1500))).add
    ((h 4 (by decide)).mul_left (6393 / 120000))

theorem zeroTerm_re (ρ : ℂ) :
    (zeroTerm ρ).re = fifthKernel (2 - ρ.re) (ρ.im ^ 2) := by
  let a := 2 - ρ.re
  let b := ρ.im
  let D : ℝ := a^2 + b^2
  have hD : Complex.normSq (2 - ρ) = D := by
    simp [D, a, b, Complex.normSq_apply, pow_two]
  have hi : (2 - ρ)⁻¹ = ⟨a / D, b / D⟩ := by
    apply Complex.ext
    · simp [Complex.inv_re, hD, a, div_eq_mul_inv]
    · simp [Complex.inv_im, hD, b, div_eq_mul_inv]
  unfold zeroTerm
  rw [hi]
  change _ = numerator5 a (b ^ 2) / D^5
  conv_lhs =>
    simp only [Complex.add_re, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  change _ = (a * D ^ 4 + (14949 / 10000) * (a ^ 2 - b ^ 2) * D ^ 3 +
    (4821 / 2500) * (a ^ 3 - 3 * a * b ^ 2) * D ^ 2 +
    (407 / 250) * (a ^ 4 - 6 * a ^ 2 * b ^ 2 + (b ^ 2) ^ 2) * D +
    (6393 / 5000) * (a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * (b ^ 2) ^ 2)) / D ^ 5
  by_cases hz : D = 0
  · simp [hz]
  · field_simp [hz]
    ring

theorem zeroTerm_re_center : (zeroTerm center).re = weight := by
  rw [zeroTerm_re]
  convert fifthKernel_center using 2 <;> norm_num [center]

theorem zeroTerm_re_add_reflect_nonneg {ρ : ℂ} (hl : 0 ≤ ρ.re) (hu : ρ.re ≤ 1) :
    0 ≤ (zeroTerm ρ).re + (zeroTerm (1 - ρ)).re := by
  rw [zeroTerm_re, zeroTerm_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub, neg_sq]
  have hx : ((1 / 2 : ℝ) - ρ.re)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
  have h₁ : 2 - ρ.re = 3 / 2 + (1 / 2 - ρ.re) := by ring
  have h₂ : 2 - (1 - ρ.re) = 3 / 2 - (1 / 2 - ρ.re) := by ring
  rw [h₁, h₂]
  exact fifthKernel_pair_nonneg _ _ hx (sq_nonneg _)

/-- Real Hadamard sums can be indexed by the entire divisor. The reflected half
sum removes the need to choose representatives of the two-element orbits. -/
theorem center_le_zeroSum (mult : ℂ → ℕ)
    (href : ∀ ρ, mult (1 - ρ) = mult ρ)
    (hstrip : ∀ ρ, mult ρ ≠ 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hsum : Summable (fun ρ : ℂ => (mult ρ : ℝ) * (zeroTerm ρ).re)) :
    (mult center : ℝ) * weight ≤ ∑' ρ : ℂ, (mult ρ : ℝ) * (zeroTerm ρ).re := by
  classical
  let f : ℂ → ℝ := fun ρ => if ρ = center then 0 else (mult ρ : ℝ) * (zeroTerm ρ).re
  let e : ℂ ≃ ℂ :=
    { toFun := fun ρ => 1 - ρ
      invFun := fun ρ => 1 - ρ
      left_inv := fun ρ => by ring
      right_inv := fun ρ => by ring }
  have hs : Summable f := hsum.congr_cofinite (by
    filter_upwards [Filter.eventually_cofinite_ne center] with ρ hρ
    change _ = (if ρ = center then 0 else _)
    simp only [hρ, ↓reduceIte])
  have hse : Summable (fun ρ => f (e ρ)) := e.summable_iff.mpr hs
  have hsym : ∑' ρ, f (e ρ) = ∑' ρ, f ρ := e.tsum_eq f
  have hc (ρ : ℂ) : 1 - ρ = center ↔ ρ = center := by
    constructor
    · intro h
      linear_combination -h
    · intro h
      rw [h]
      norm_num [center]
  have hp : ∀ ρ, 0 ≤ f ρ + f (e ρ) := by
    intro ρ
    change 0 ≤ f ρ + f (1 - ρ)
    by_cases hρ : ρ = center
    · change 0 ≤ (if ρ = center then 0 else _) + (if 1 - ρ = center then 0 else _)
      subst ρ
      have hcenter : 1 - center = center := (hc center).mpr rfl
      simp only [hcenter, eq_self, ↓reduceIte, add_zero, le_refl]
    · change 0 ≤ (if ρ = center then 0 else _) + (if 1 - ρ = center then 0 else _)
      simp only [hρ, mt (hc ρ).mp hρ, ↓reduceIte, href, ← mul_add]
      by_cases hm : mult ρ = 0
      · simp [hm]
      · exact mul_nonneg (Nat.cast_nonneg _) (zeroTerm_re_add_reflect_nonneg
          (hstrip ρ hm).1 (hstrip ρ hm).2)
  have hnonneg : 0 ≤ ∑' ρ : ℂ, (f ρ + f (e ρ)) := tsum_nonneg hp
  rw [hs.tsum_add hse, hsym] at hnonneg
  rw [hsum.tsum_eq_add_tsum_ite center, zeroTerm_re_center]
  change _ ≤ _ + ∑' ρ, f ρ
  linarith

/-- The contribution of the (k+1)-st power of a prime ideal of norm (q). -/
def primePowerTerm (q : ℕ) (k : ℕ) : ℝ :=
  Real.log q * eulerPoly ((k + 1 : ℕ) * Real.log q) / (q : ℝ) ^ (2 * (k + 1))

/-- A local logarithmic Euler summand in the exponential form. -/
def primePowerFunction (q k : ℕ) (s : ℂ) : ℂ :=
  (Real.log q : ℂ) * Complex.exp (-((k + 1 : ℕ) * Real.log q : ℝ) * s)

theorem jet_primePowerFunction (q k : ℕ) (hq : 0 < q) :
    (jet (primePowerFunction q k)).re = primePowerTerm q k := by
  let x : ℝ := (k + 1 : ℕ) * Real.log q
  let f : ℂ → ℂ := fun s => Complex.exp ((-(x : ℂ)) * s)
  have ha : AnalyticAt ℂ f 2 := by unfold f; fun_prop
  change (jet (fun s => (Real.log q : ℂ) * f s)).re = _
  have hscalar (n : ℕ) :
      iteratedDeriv n (fun s => (Real.log q : ℂ) * f s) 2 =
        (Real.log q : ℂ) * ((-(x : ℂ)) ^ n * Complex.exp ((-(x : ℂ)) * 2)) := by
    rw [iteratedDeriv_const_mul _ ha.contDiffAt]
    simp only [f, iteratedDeriv_cexp_const_mul]
  simp only [jet, hscalar, f]
  have hpow (n : ℕ) : Real.exp ((n : ℝ) * Real.log q) = (q : ℝ) ^ n := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, Real.exp_log hq', pow_succ]
  have hexp : Real.exp (-x * 2) = ((q : ℝ) ^ (2 * (k + 1)))⁻¹ := by
    rw [show -x * 2 = -((2 * (k + 1) : ℕ) : ℝ) * Real.log q by push_cast; unfold x; push_cast; ring,
      neg_mul, Real.exp_neg, hpow]
  have hcomplex : Complex.exp (-(x : ℂ) * 2) = (Real.exp (-x * 2) : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] using
      (Complex.ofReal_exp (-x * 2)).symm
  rw [hcomplex]
  change ((Real.log q : ℂ) * (Real.exp (-x * 2) : ℂ) - _ + _ - _ + _).re = _
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  simp only [← neg_mul, hexp]
  unfold primePowerTerm eulerPoly
  change _ = Real.log q * (1 + _ * x + _ * x^2 + _ * x^3 + _ * x^4) / _
  ring

theorem hasSum_primePowerJet {ι : Type*} (N : ι → ℕ) (hN : ∀ P, 0 < N P)
    (g : ℂ → ℂ)
    (h : ∀ j : ℕ, j ≤ 4 →
      HasSum (fun a : ι × ℕ => (iteratedDeriv j (primePowerFunction (N a.1) a.2) 2).re)
        (iteratedDeriv j g 2).re) :
    HasSum (fun a : ι × ℕ => primePowerTerm (N a.1) a.2) (jet g).re :=
  (hasSum_jet_re h).congr_fun fun a => (jet_primePowerFunction _ _ (hN a.1)).symm

theorem primePowerTerm_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    0 ≤ primePowerTerm q k := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  unfold primePowerTerm eulerPoly
  positivity

theorem eight_mul_sum_primePowerTerm (p : ℕ) (hp : 0 < p) :
    (8 : ℝ) * (∑ k ∈ Finset.range 3, primePowerTerm (p ^ 3) k) =
      primePart p (Real.log p) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, primePowerTerm,
    Nat.cast_pow, Real.log_pow, primePart]
  norm_num
  field_simp [hpR]
  ring

/-- Two disjoint families of eight prime ideals, with norms 2³ and 3³, give
the two actual finite truncations used by the numerical certificate. -/
theorem primeParts_le_eulerSum {ι : Type*} (N : ι → ℕ) (hN : ∀ P, 1 ≤ N P)
    (P₂ P₃ : Fin 8 ↪ ι) (h₂ : ∀ i, N (P₂ i) = 2 ^ 3)
    (h₃ : ∀ i, N (P₃ i) = 3 ^ 3)
    (hsum : Summable (fun a : ι × ℕ => primePowerTerm (N a.1) a.2)) :
    primePart 2 (Real.log 2) + primePart 3 (Real.log 3) ≤
      ∑' a : ι × ℕ, primePowerTerm (N a.1) a.2 := by
  classical
  let S₂ := (Finset.univ.map P₂).product (Finset.range 3)
  let S₃ := (Finset.univ.map P₃).product (Finset.range 3)
  have hd : Disjoint S₂ S₃ := Finset.disjoint_left.mpr (by
    intro a ha hb
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (Finset.mem_product.mp ha).1
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (Finset.mem_product.mp hb).1
    have h := (h₂ i).symm.trans ((congrArg N (hi.trans hj.symm)).trans (h₃ j))
    norm_num at h)
  have hfin (p : ℕ) (hp : 0 < p) (P : Fin 8 ↪ ι) (hP : ∀ i, N (P i) = p ^ 3) :
      ∑ a ∈ (Finset.univ.map P).product (Finset.range 3), primePowerTerm (N a.1) a.2 =
        primePart p (Real.log p) := by
    trans ∑ i ∈ Finset.univ.map P, ∑ k ∈ Finset.range 3, primePowerTerm (N i) k
    · exact Finset.sum_product' _ _ (fun i k => primePowerTerm (N i) k)
    rw [Finset.sum_map]
    simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact eight_mul_sum_primePowerTerm p hp
  have h₂' : (∑ a ∈ S₂, primePowerTerm (N a.1) a.2) = primePart 2 (Real.log 2) := by
    simpa only [Nat.cast_ofNat] using hfin 2 (by decide) P₂ h₂
  have h₃' : (∑ a ∈ S₃, primePowerTerm (N a.1) a.2) = primePart 3 (Real.log 3) := by
    simpa only [Nat.cast_ofNat] using hfin 3 (by decide) P₃ h₃
  rw [← h₂', ← h₃', ← Finset.sum_union hd]
  exact hsum.sum_le_tsum _ fun a _ => primePowerTerm_nonneg (hN a.1) _

end
end MO404462Q1

end

section

/-! The analytic-order endpoint with a zero divisor and actual prime-ideal norms. -/

open Filter
open scoped Topology NumberField

namespace MO404462Q1

open MO404462Final

noncomputable section

def multiplicity (F : ℂ → ℂ) (ρ : ℂ) : ℕ := (analyticOrderAt F ρ).toNat

theorem multiplicity_reflect {F : ℂ → ℂ} (hFE : ∀ s, F (1 - s) = F s) (ρ : ℂ) :
    multiplicity F (1 - ρ) = multiplicity F ρ := by
  let g : ℂ → ℂ := fun s => 1 - s
  have hg : AnalyticAt ℂ g ρ := by unfold g; fun_prop
  have hg' : deriv g ρ ≠ 0 := by simp [g]
  have heq : F ∘ g = F := funext hFE
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := F) hg hg'
  rw [heq] at h
  exact congrArg ENat.toNat h.symm

theorem multiplicity_strip {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFE : ∀ s, F (1 - s) = F s) (hRight : ∀ s : ℂ, 1 < s.re → F s ≠ 0)
    {ρ : ℂ} (hρ : multiplicity F ρ ≠ 0) : 0 ≤ ρ.re ∧ ρ.re ≤ 1 := by
  have hzero : F ρ = 0 := by
    by_contra hn
    exact hρ (by simp [multiplicity, (hF.analyticAt ρ).analyticOrderAt_eq_zero.mpr hn])
  refine ⟨le_of_not_gt ?_, le_of_not_gt (fun h => hRight ρ h hzero)⟩
  intro hl
  have hr : 1 < (1 - ρ).re := by simp; linarith
  exact hRight _ hr ((hFE _).trans hzero)

theorem analyticOrderAt_eq_multiplicity {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF₂ : F 2 ≠ 0) (ρ : ℂ) : analyticOrderAt F ρ = (multiplicity F ρ : ℕ∞) := by
  have hfin : analyticOrderAt F ρ ≠ ⊤ := by
    intro htop
    have hzero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero ρ hF.analyticAt).mp htop
    exact hF₂ (congrFun hzero 2)
  exact (ENat.natCast_toNat hfin).symm

/-- Cancellation of the first-order Hadamard constant. The expansion at 1
and reflection turn the constant into minus the real sum of (1/ρ).
The expansions are written in genus-one form and retain multiplicities. -/
theorem hasSum_hadamard_first (mult : ℂ → ℕ) (a b c : ℝ)
    (href : ∀ ρ, mult (1 - ρ) = mult ρ)
    (hbase : HasSum (fun ρ : ℂ => (mult ρ : ℝ) * (ρ⁻¹).re) a)
    (h1 : HasSum (fun ρ : ℂ => (mult ρ : ℝ) * (((1 - ρ)⁻¹).re + (ρ⁻¹).re)) (-2 * b))
    (h2 : HasSum (fun ρ : ℂ => (mult ρ : ℝ) * (((2 - ρ)⁻¹).re + (ρ⁻¹).re))
      (c - b)) :
    HasSum (fun ρ : ℂ => (mult ρ : ℝ) * ((2 - ρ)⁻¹).re) c := by
  have hreflect : HasSum (fun ρ : ℂ => (mult ρ : ℝ) * (((1 - ρ)⁻¹).re)) a := by
    let e : ℂ ≃ ℂ :=
      { toFun := fun ρ => 1 - ρ
        invFun := fun ρ => 1 - ρ
        left_inv := fun ρ => by ring
        right_inv := fun ρ => by ring }
    have h := e.hasSum_iff.mpr hbase
    exact h.congr_fun (fun ρ => by simp only [e, Function.comp_apply, Equiv.coe_fn_mk, href])
  have he := (hreflect.add hbase).unique (h1.congr_fun fun ρ => by rw [mul_add])
  have hb : b = -a := by linarith
  have hvalue : c - b - a = c := by rw [hb]; ring
  rw [← hvalue]
  exact (h2.sub hbase).congr_fun (fun ρ => by simp only [mul_add, add_sub_cancel_right])

def completionMultiplier (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  s * (s - 1) * gammaFactor K s

theorem jet_logDeriv_completion {K : Type*} [Field K] [NumberField K]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF₂ : F 2 ≠ 0) :
    jet (logDeriv F) =
      jet (logDeriv (completionMultiplier K)) + jet (logDeriv (zetaOfCompletion K F)) := by
  let F₁ := completionMultiplier K
  let F₂ := zetaOfCompletion K F
  let a : ℂ := 2
  have hop : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hhalf : ∀ᶠ s : ℂ in 𝓝 a, 1 < s.re := hop.mem_nhds (by norm_num [a])
  have hpart {s : ℂ} (hs : 1 < s.re) :
      F₁ s * F₂ s = F s := by
    have hz : s ≠ (0 : ℂ) := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
    have ho : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
    have hG := reciprocalGammaFactor_mul_gammaFactor K (zero_lt_one.trans hs)
    change (s * (s - 1) * gammaFactor K s) * zetaOfCompletion K F s = F s
    rw [zetaOfCompletion_eq K hz]
    calc
      _ = (reciprocalGammaFactor K s * gammaFactor K s) * F s := by
        field_simp
      _ = _ := by rw [hG, one_mul]
  have he : F =ᶠ[𝓝 a] (fun s => F₁ s * F₂ s) := hhalf.mono (fun _ hs => (hpart hs).symm)
  have hp : F₁ a * F₂ a ≠ 0 := by rw [← he.eq_of_nhds]; exact hF₂
  have h₁ := left_ne_zero_of_mul hp
  have h₂ := right_ne_zero_of_mul hp
  have ha₂ : AnalyticAt ℂ F₂ a :=
    analyticOnNhd_zetaOfCompletion K hF a (by norm_num [a])
  have hdiv : F₁ =ᶠ[𝓝 a] (fun s => F s / F₂ s) := by
    filter_upwards [he, ha₂.continuousAt.eventually_ne h₂] with s hs hn
    change F s = F₁ s * F₂ s at hs
    rw [hs, mul_div_cancel_right₀ _ hn]
  have ha₁ : AnalyticAt ℂ F₁ a := ((hF.analyticAt a).div ha₂ h₂).congr hdiv.symm
  have he' : logDeriv F =ᶠ[𝓝 a] logDeriv F₁ + logDeriv F₂ := by
    have hd₁ := (ha₁.eventually_analyticAt).mono (fun _ h => h.differentiableAt)
    have hd₂ := (ha₂.eventually_analyticAt).mono (fun _ h => h.differentiableAt)
    filter_upwards [logDeriv_congr_nhds he, hd₁, hd₂,
      ha₁.continuousAt.eventually_ne h₁,
      ha₂.continuousAt.eventually_ne h₂] with s hs d₁ d₂ n₁ n₂
    exact hs.trans (logDeriv_mul s n₁ n₂ d₁ d₂)
  exact (jet_congr he').trans (jet_add (ha₁.deriv.div ha₁ h₁) (ha₂.deriv.div ha₂ h₂))

/-- The prime-power expansion for the uncompleted zeta and the archimedean
evaluation combine with the actual completed logarithmic derivative. -/
theorem euler_completion_hasSum {K : Type*} [Field K] [NumberField K]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF₂ : F 2 ≠ 0)
    (hArch : (jet (logDeriv (completionMultiplier K))).re = arch)
    (hEuler : HasSum (fun a : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
      primePowerTerm (Ideal.absNorm a.1.asIdeal) a.2)
      (jet (-logDeriv (zetaOfCompletion K F))).re) :
    HasSum (fun a : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
      primePowerTerm (Ideal.absNorm a.1.asIdeal) a.2) (arch - (jet (logDeriv F)).re) := by
  rw [jet_logDeriv_completion (K := K) hF hF₂, Complex.add_re, hArch]
  rw [jet_neg, Complex.neg_re] at hEuler
  convert hEuler using 1
  ring

/-- The numerical certificate takes the actual completed-function jet on
both sides. The two expansions and the archimedean evaluation are explicit. -/
theorem center_bound_of_expansions {K : Type*} [Field K] [NumberField K]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFE : ∀ s, F (1 - s) = F s) (hRight : ∀ s : ℂ, 1 < s.re → F s ≠ 0)
    (P₂ P₃ : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (h₂ : ∀ i, Ideal.absNorm (P₂ i).asIdeal = 2 ^ 3)
    (h₃ : ∀ i, Ideal.absNorm (P₃ i).asIdeal = 3 ^ 3)
    (hHadamard : HasSum (fun ρ : ℂ => (multiplicity F ρ : ℝ) * (zeroTerm ρ).re)
      (jet (logDeriv F)).re)
    (hEuler : HasSum (fun a : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
      primePowerTerm (Ideal.absNorm a.1.asIdeal) a.2) (arch - (jet (logDeriv F)).re)) :
    (multiplicity F center : ℝ) * weight ≤
      arch - primePart 2 (Real.log 2) - primePart 3 (Real.log 3) := by
  have hZ := center_le_zeroSum (multiplicity F) (multiplicity_reflect hFE)
    (fun _ h => multiplicity_strip hF hFE hRight h) hHadamard.summable
  have hN (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : 1 ≤ Ideal.absNorm P.asIdeal := by
    exact Nat.one_le_iff_ne_zero.mpr (norm_ne_zero K ⟨P.asIdeal, P.ne_bot⟩)
  have hE := primeParts_le_eulerSum _ hN P₂ P₃ h₂ h₃ hEuler.summable
  rw [hHadamard.tsum_eq] at hZ
  rw [hEuler.tsum_eq] at hE
  linarith

/-- The final conclusion for the very continuation constructed from the real
ideal series, given the analytic upper bound and the local Artin factorization. -/
theorem double_zero_of_completion {K : Type*} [Field K] [NumberField K]
    {F L R : ℂ → ℂ} {n : ℕ} (hF : Differentiable ℂ F) (hF₂ : F 2 ≠ 0)
    (hagrees : ∀ s : ℂ, 1 < s.re →
      F s = s * (s - 1) * gammaFactor K s * NumberField.dedekindZeta K s)
    (hFE : ∀ s, F (1 - s) = F s)
    (hL : AnalyticAt ℂ L center) (hR : AnalyticAt ℂ R center)
    (hfac : zetaOfCompletion K F =ᶠ[𝓝 center] (L ^ 2) * R)
    (hn : analyticOrderAt L center = (n : ℕ∞)) (hnPos : 0 < n)
    (hbound : (multiplicity F center : ℝ) * weight ≤
      arch - primePart 2 (Real.log 2) - primePart 3 (Real.log 3)) :
    OMA.S_mo_404462.IsDedekindZetaContinuation K (zetaOfCompletion K F) ∧
      zetaOfCompletion K F center = 0 ∧ deriv (zetaOfCompletion K F) center = 0 ∧
      iteratedDeriv 2 (zetaOfCompletion K F) center ≠ 0 := by
  have hmult := analyticOrderAt_eq_multiplicity hF hF₂ center
  have hm := (zetaOfCompletion_order K hF).trans hmult
  have he := order_even_of_reflection (hF.analyticAt _) hmult
    (Eventually.of_forall fun s => (hFE s).symm)
  have ho := (final_of_bridge hL hR hfac hm hn he hnPos hbound).1
  have ha := analyticOnNhd_zetaOfCompletion K hF center (by norm_num [center])
  exact ⟨isContinuation_zetaOfCompletion K hF hagrees, double_zero_derivatives ha ho⟩

open OMA.S_mo_404462 in
/-- Conditional proof of the exact degree-24 target. -/
theorem target_of_completion (hirr : Irreducible definingPolynomial) :
    letI : Fact (Irreducible definingPolynomial) := ⟨hirr⟩
    ∀ {F L R : ℂ → ℂ} {n : ℕ},
      Differentiable ℂ F → F 2 ≠ 0 →
      (∀ s : ℂ, 1 < s.re →
        F s = s * (s - 1) * gammaFactor (AdjoinRoot definingPolynomial) s *
          NumberField.dedekindZeta (AdjoinRoot definingPolynomial) s) →
      (∀ s, F (1 - s) = F s) →
      AnalyticAt ℂ L center → AnalyticAt ℂ R center →
      zetaOfCompletion (AdjoinRoot definingPolynomial) F =ᶠ[𝓝 center] (L ^ 2) * R →
      analyticOrderAt L center = (n : ℕ∞) → 0 < n →
      (multiplicity F center : ℝ) * weight ≤
        arch - primePart 2 (Real.log 2) - primePart 3 (Real.log 3) →
      target := by
  let : Fact (Irreducible definingPolynomial) := ⟨hirr⟩
  intro F L R n hF hF₂ hagrees hFE hL hR hfac hn hnPos hbound
  exact ⟨hirr, zetaOfCompletion (AdjoinRoot definingPolynomial) F,
    double_zero_of_completion hF hF₂ hagrees hFE hL hR hfac hn hnPos hbound⟩

end
end MO404462Q1

end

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

/-! Derive the Euler jet from a locally uniform logarithmic-derivative series. -/

open Filter
open scoped Topology

namespace MO404462Q1

theorem hasSum_iteratedDeriv_of_locallyUniform {ι : Type*} {U : Set ℂ}
    {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (hU : IsOpen U)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (h : TendstoLocallyUniformlyOn (fun S : Finset ι => fun z => ∑ i ∈ S, f i z) g atTop U)
    {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    HasSum (fun i => iteratedDeriv n (f i) z) (iteratedDeriv n g z) := by
  classical
  have hA (S : Finset ι) : AnalyticOnNhd ℂ (fun w => ∑ i ∈ S, f i w) U := by
    intro w hw
    exact S.analyticAt_fun_sum (fun i _ => hf i w hw)
  have hiter (k : ℕ) : TendstoLocallyUniformlyOn
      (fun S : Finset ι => iteratedDeriv k (fun w => ∑ i ∈ S, f i w))
      (iteratedDeriv k g) atTop U := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using h
    | succ k ih =>
      have hh (S : Finset ι) : DifferentiableOn ℂ
          (iteratedDeriv k (fun w => ∑ i ∈ S, f i w)) U := by
        intro w hw
        rw [iteratedDeriv_eq_iterate]
        exact ((hA S w hw).iterated_deriv k).differentiableAt.differentiableWithinAt
      simpa only [Function.comp_def, iteratedDeriv_succ] using
        ih.deriv (Eventually.of_forall hh) hU
  have ht := (hiter n).tendsto_at hz
  have hsum (S : Finset ι) :
      iteratedDeriv n (fun w => ∑ i ∈ S, f i w) z = ∑ i ∈ S, iteratedDeriv n (f i) z :=
    iteratedDeriv_fun_sum (fun i _ => (hf i z hz).contDiffAt)
  change Tendsto (fun S : Finset ι => ∑ i ∈ S, iteratedDeriv n (f i) z)
    atTop (𝓝 (iteratedDeriv n g z))
  simpa only [hsum] using ht

theorem hasSum_primePowerJet_of_locallyUniform {ι : Type*} (N : ι → ℕ)
    (hN : ∀ P, 0 < N P) {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h₂ : (2 : ℂ) ∈ U)
    (h : TendstoLocallyUniformlyOn (fun S : Finset (ι × ℕ) =>
      fun z => ∑ a ∈ S, primePowerFunction (N a.1) a.2 z) g atTop U) :
    HasSum (fun a : ι × ℕ => primePowerTerm (N a.1) a.2) (jet g).re := by
  apply hasSum_primePowerJet N hN
  intro n _
  have hf (a : ι × ℕ) : AnalyticOnNhd ℂ (primePowerFunction (N a.1) a.2) U := by
    intro z hz
    unfold primePowerFunction
    fun_prop
  exact Complex.reCLM.hasSum (hasSum_iteratedDeriv_of_locallyUniform hU hf h h₂ n)

/-- A summable majorant at one real point to the left of 2 justifies all
four termwise derivatives on a common open half-plane. -/
theorem hasSum_primePowerJet_of_abscissa {ι : Type*} (N : ι → ℕ)
    (hN : ∀ P, 0 < N P) {g : ℂ → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hsum : Summable (fun a : ι × ℕ => ‖primePowerFunction (N a.1) a.2 (σ : ℂ)‖))
    (heq : ∀ z : ℂ, σ < z.re →
      (∑' a : ι × ℕ, primePowerFunction (N a.1) a.2 z) = g z) :
    HasSum (fun a : ι × ℕ => primePowerTerm (N a.1) a.2) (jet g).re := by
  let U : Set ℂ := Complex.re ⁻¹' Set.Ioi σ
  have hU : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  have h₂ : (2 : ℂ) ∈ U := by simpa [U] using hσ
  have hbound (a : ι × ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖primePowerFunction (N a.1) a.2 z‖ ≤ ‖primePowerFunction (N a.1) a.2 (σ : ℂ)‖ := by
    have hlog : 0 ≤ Real.log (N a.1) :=
      Real.log_nonneg (by exact_mod_cast hN a.1)
    have hweight : 0 ≤ ((a.2 + 1 : ℕ) : ℝ) * Real.log (N a.1) := by positivity
    unfold primePowerFunction
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hz) (neg_nonpos.mpr hweight)))
      (norm_nonneg _)
  have hh := (tendstoUniformlyOn_tsum (s := U) hsum hbound).tendstoLocallyUniformlyOn
  exact hasSum_primePowerJet_of_locallyUniform N hN hU h₂
    (hh.congr_right (fun z hz => heq z hz))

end MO404462Q1

end

section

/-! Evaluate the archimedean expression once four polygamma values are known. -/

namespace MO404462Q1

open MO404462Final

noncomputable section

/-- The logarithmic derivative of the pole factors, conductor exponential
and twelve complex Gamma factors in the target normalization. -/
def archLogDerivative (s : ℂ) : ℂ :=
  (s - 0)⁻¹ + (s - 1)⁻¹ +
    ((8 * Real.log 163 - 12 * (Real.log 2 + Real.log Real.pi) : ℝ) : ℂ) +
    12 * Complex.digamma s

theorem digamma_two_re : (Complex.digamma 2).re = 1 - Real.eulerMascheroniConstant := by
  have h := Complex.digamma_apply_add_one 1 (by
    intro m hm
    have hreal := congrArg Complex.re hm
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hreal
    linarith [Nat.cast_nonneg (α := ℝ) m])
  norm_num [Complex.digamma_one] at h
  rw [h]
  simp [sub_eq_add_neg, add_comm]

theorem jet_archLogDerivative
    (h₁ : (iteratedDeriv 1 Complex.digamma 2).re = zetaInteger 2 - 1)
    (h₂ : (iteratedDeriv 2 Complex.digamma 2).re = -2 * (zetaInteger 3 - 1))
    (h₃ : (iteratedDeriv 3 Complex.digamma 2).re = 6 * (zetaInteger 4 - 1))
    (h₄ : (iteratedDeriv 4 Complex.digamma 2).re = -24 * (zetaInteger 5 - 1)) :
    (jet archLogDerivative).re = arch := by
  let c : ℂ := ((8 * Real.log 163 - 12 * (Real.log 2 + Real.log Real.pi) : ℝ) : ℂ)
  have hd : AnalyticAt ℂ Complex.digamma 2 := by
    have hi : AnalyticAt ℂ (fun s => (Complex.Gamma s)⁻¹) 2 :=
      Complex.differentiable_one_div_Gamma.analyticAt _
    have hn : Complex.Gamma (2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg : AnalyticAt ℂ Complex.Gamma 2 := by simpa only [Pi.inv_def, inv_inv] using hi.inv (inv_ne_zero hn)
    rw [Complex.digamma_def, logDeriv]
    exact hg.deriv.div hg hn
  have ha₀ : AnalyticAt ℂ (fun s : ℂ => (s - 0)⁻¹) 2 := by
    exact (analyticAt_id.sub analyticAt_const).inv (by norm_num)
  have ha₁ : AnalyticAt ℂ (fun s : ℂ => (s - 1)⁻¹) 2 := by
    exact (analyticAt_id.sub analyticAt_const).inv (by norm_num)
  have hc : AnalyticAt ℂ (fun _ : ℂ => c) 2 := analyticAt_const
  have hfun : archLogDerivative =
      (((fun s : ℂ => (s - 0)⁻¹) + (fun s => (s - 1)⁻¹)) +
        (fun _ => c) + (fun s => 12 * Complex.digamma s)) := by
    funext s
    rfl
  rw [hfun]
  have hd' : AnalyticAt ℂ (fun s => 12 * Complex.digamma s) 2 := analyticAt_const.mul hd
  rw [jet_add ((ha₀.add ha₁).add hc) hd',
    jet_add (ha₀.add ha₁) hc, jet_add ha₀ ha₁, jet_inv_sub, jet_inv_sub]
  have hjc : jet (fun _ => c) = c := by simp [jet, iteratedDeriv_const]
  have hjd : jet (fun s => 12 * Complex.digamma s) = 12 * jet Complex.digamma := by
    simp only [jet, iteratedDeriv_const_mul_field]
    ring
  rw [hjc, hjd, Complex.add_re, Complex.add_re, Complex.add_re, Complex.mul_re, jet_re,
    digamma_two_re, h₁, h₂, h₃, h₄]
  have hζ₂ : zetaInteger 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hζ₄ : zetaInteger 4 = Real.pi ^ 4 / 90 := hasSum_zeta_four.tsum_eq
  simp only [hζ₂, hζ₄, arch, c, Complex.ofReal_re]
  norm_num [zeroTerm, Complex.add_re, Complex.mul_re, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]
  ring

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

namespace TargetSplittingLocal
end TargetSplittingLocal
open TargetSplittingLocal

private abbrev TargetSplittingLocal.K := AdjoinRoot definingPolynomial

private theorem TargetSplittingLocal.cubic_int_monic : (cubic : ℤ[X]).Monic := by unfold cubic; monicity!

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

namespace TargetDiscriminantLocal
end TargetDiscriminantLocal
open TargetDiscriminantLocal

private abbrev TargetDiscriminantLocal.K := AdjoinRoot definingPolynomial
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

section

/-! Exact coefficient certificates for the quartic automorphisms. -/

namespace MO404462Q1.QuarticCertificate

open PolynomialCertificate

-- In increasing coefficient order. The image of the original generator
-- identifies its field with this smaller polynomial quotient.
def reducedCoefficients : List ℚ :=
  [512, -1280, 2816,
    -6976, 16672, -23248,
    38488, -66440, 70068,
    -39587, 41175, -76152,
    67224, -12988, -8012,
    -1638, 3810, -436,
    -324, 52, -12,
    16, -2, -3,
    1]

def originalGenerator : List ℚ :=
  [-180590330021542677774594820648734398731/399234288371776290534539065372257247435, 14653576672058234670671927228627177838113/1596937153487105162138156261489028989740, -2825534463447038205172663724464220654609/239540573023065774320723439223354348461,
    122511830502262762578756896468257189311141/3193874306974210324276312522978057979480, -241876658354230581757812819215918096919827/3193874306974210324276312522978057979480, 5060356558508261446506036034328031923126657/38326491683690523891315750275736695753760,
    -3313166111955786799589137507407219083386925/15330596673476209556526300110294678301504, 40016453065547351547526686285699131998438307/153305966734762095565263001102946783015040, -34379047865420252339481270485571420121546151/204407955646349460753684001470595710686720,
    85238550155530410603758923730153254986432569/613223866939048382261052004411787132060160, -6719011181180085145354797624937929700959431/25550994455793682594210500183824463835840, 22400580563481048380362123623069772247030479/76652983367381047782631500551473391507520,
    -4161321403855896448316374239216504599483043/51101988911587365188421000367648927671680, -5771905729318477720626758454618759304363037/153305966734762095565263001102946783015040, -267709627896152759004962934549965159678581/306611933469524191130526002205893566030080,
    1796172964700517852557033260356214338231493/102203977823174730376842000735297855343360, -430739288875611127962539993288658815509243/153305966734762095565263001102946783015040, -231185114051040161573180783859332416494527/153305966734762095565263001102946783015040,
    39549657058304073127500712069285774260083/153305966734762095565263001102946783015040, -4766948769047443890727695901978038863767/153305966734762095565263001102946783015040, 1369145241932491372755073135451695476083/19163245841845261945657875137868347876880,
    -4564031697391479129074389544196076405639/306611933469524191130526002205893566030080, -2614471329258366205102589230909057486999/204407955646349460753684001470595710686720, 1020323075027500336219349754840855878981/204407955646349460753684001470595710686720]

def quarticGeneratorImage : List ℚ :=
  [-51658620779228507028687389671890915429/79846857674355258106907813074451449487, -667734064818816834629537661218323371682/239540573023065774320723439223354348461, -9664597350422183988104254456035654057203/1916324584184526194565787513786834787688,
    35918409707826230226732333843364259652205/3832649168369052389131575027573669575376, 9848713712607934825394841248826712284761/7665298336738104778263150055147339150752, 236420803189733058790938200000223686397151/15330596673476209556526300110294678301504,
    -595380870152689565703579690801156998497901/10220397782317473037684200073529785534336, 775598512275857326193479742389796382676125/20440795564634946075368400147059571068672, 251077249727477753421978626204808864122743/40881591129269892150736800294119142137344,
    2494948310313390782690380206439466590567129/122644773387809676452210400882357426412032, -353436183998046687571320015550096026242867/5110198891158736518842100036764892767168, 251078358824616675441808626461031285655757/7665298336738104778263150055147339150752,
    93796581767722484033404555746371930142877/10220397782317473037684200073529785534336, -4171614882001427877024050494347885241425/1277549722789684129710525009191223191792, -259135765208000080445782481000651771672807/61322386693904838226105200441178713206016,
    25377825830276296141723667758047820634857/20440795564634946075368400147059571068672, 9781466320394764103651332413390843689443/30661193346952419113052600220589356603008, -2579886805058263010458051683622406827517/30661193346952419113052600220589356603008,
    -5083639354916412945401597653969236257/10220397782317473037684200073529785534336, -520610930103332278568612342612366486107/30661193346952419113052600220589356603008, 36421029869446336476125848170856014537/5110198891158736518842100036764892767168,
    72419264574711701790707072835506294155/30661193346952419113052600220589356603008, -184339297587392545416667884926896283471/122644773387809676452210400882357426412032, 8994195444141026876937386403140290015/122644773387809676452210400882357426412032]

def normalizerImage : List ℚ :=
  [1007961523130246868387136670374206180604/1197702865115328871603617196116771742305, 2469100608342026431930645219911020666528/1197702865115328871603617196116771742305, -2792837396507170439972541806219457860387/4790811460461315486414468784467086969220,
    -10437448599583749327356599653064265009213/1916324584184526194565787513786834787688, -67424841289938359701118734957355823744109/19163245841845261945657875137868347876880, -24191010632757611451982115161394737418777/1596937153487105162138156261489028989740,
    993189861610943016079460206362794711380161/12775497227896841297105250091912231917920, -3715864649545504400950314783275675176241621/51101988911587365188421000367648927671680, 275683466156132107419460265834501422253179/153305966734762095565263001102946783015040,
    -79967271060921743452039122656311768111451/4790811460461315486414468784467086969220, 403789377012080693758518021751131658818631/3832649168369052389131575027573669575376, -1157495977921371625862396449565999141724397/12775497227896841297105250091912231917920,
    310899602799969034255409742441307736647589/38326491683690523891315750275736695753760, 61601808761077889108868806497323672747903/5110198891158736518842100036764892767168, 274781114853487469458797292338375764219597/76652983367381047782631500551473391507520,
    -36317546601551537744780281469554257355121/7665298336738104778263150055147339150752, 3967894135287405197476896619054266298777/12775497227896841297105250091912231917920, 14232734712808570395851624574615775698073/38326491683690523891315750275736695753760,
    -565631796016660436480440959858157715513/12775497227896841297105250091912231917920, 125398562139905407139456565263824265153/6387748613948420648552625045956115958960, -1665631524669388792138505201075963922137/76652983367381047782631500551473391507520,
    14337604448930152443353651812542069663/10220397782317473037684200073529785534336, 592089525047326642268538030779242310989/153305966734762095565263001102946783015040, -1358848034847215128286975682574700221/1277549722789684129710525009191223191792]

def squareImage : List ℚ :=
  [109547135838471534430732510342052999903/159693715348710516213815626148902898974, -500610381927918595174496499166409361571/319387430697421032427631252297805797948, 1219861296011461075300194808306955161107/319387430697421032427631252297805797948,
    -2922895342175960271492793087494783867513/319387430697421032427631252297805797948, 8035183727982125422434807457233311197337/638774861394842064855262504595611595896, -13733523904259016277532878295005263661975/638774861394842064855262504595611595896,
    183741202325281974073619229655024140311249/5110198891158736518842100036764892767168, -783049652709293580713510090975711664184517/20440795564634946075368400147059571068672, 913411258659446769659168250048935787479769/40881591129269892150736800294119142137344,
    -948342078116875032886140928212638465308383/40881591129269892150736800294119142137344, 209327492009343469650218390468353081001129/5110198891158736518842100036764892767168, -24236642385021652079821271204170343920205/638774861394842064855262504595611595896,
    87798053127716521158925160934804221449221/10220397782317473037684200073529785534336, 5822371922871830842592997449056074785679/1277549722789684129710525009191223191792, 12936769112277692213075021370891099170285/20440795564634946075368400147059571068672,
    -45155735668686728398543057488723481551997/20440795564634946075368400147059571068672, 3024626759988713259091420931692027852699/10220397782317473037684200073529785534336, 1936157745173080824811364624005060083539/10220397782317473037684200073529785534336,
    -326091583797819445254210531595283677207/10220397782317473037684200073529785534336, 60767317962206112073506899330234259949/10220397782317473037684200073529785534336, -93225260054673920523445925400170848323/10220397782317473037684200073529785534336,
    14564507932026642395274150946793205911/10220397782317473037684200073529785534336, 69182885788534210078716593851542362349/40881591129269892150736800294119142137344, -24731565973950072858714924222860956169/40881591129269892150736800294119142137344]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in


theorem original_root_check :
    composeMod reducedCoefficients targetCoefficients originalGenerator = [] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem quartic_root_check :
    composeMod reducedCoefficients reducedCoefficients quarticGeneratorImage = [] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem normalizer_root_check :
    composeMod reducedCoefficients reducedCoefficients normalizerImage = [] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem quartic_square_check :
    composeMod reducedCoefficients quarticGeneratorImage quarticGeneratorImage =
      squareImage := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem square_square_check :
    composeMod reducedCoefficients squareImage squareImage = [0, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem normalizer_square_check :
    composeMod reducedCoefficients normalizerImage normalizerImage = squareImage := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem quartic_inversion_check :
    composeMod reducedCoefficients
      (composeMod reducedCoefficients quarticGeneratorImage normalizerImage)
      quarticGeneratorImage = normalizerImage := by decide +kernel


end MO404462Q1.QuarticCertificate

end

section

/-! Coefficient certificate for the real generator of the sextic fixed field. -/

namespace MO404462Q1.QuarticCertificate

open PolynomialCertificate

def sexticCoefficients : List ℚ := [65, -269, 233, 71, -33, -3, 1]

def sexticRootImage : List ℚ :=
  [-163160336308306147176902013160711708203/79846857674355258106907813074451449487, -2475644528164990506751108475690241658805/958162292092263097282893756893417393844, -20451508124788294645360611908097497373197/1916324584184526194565787513786834787688,
    32661332589037536834258743637781662773471/1277549722789684129710525009191223191792, -62085128910716041226423725424294482528441/7665298336738104778263150055147339150752, 157621111875938918340004607959431398335697/5110198891158736518842100036764892767168,
    -3922933636601087536944570842170060738473071/30661193346952419113052600220589356603008, 2361765986697251615030874456542111444715485/20440795564634946075368400147059571068672, -409025037615749406827090312173439343265135/30661193346952419113052600220589356603008,
    742702562141432753527802665101435020390963/20440795564634946075368400147059571068672, -1199660192809650396352238800180697038733735/7665298336738104778263150055147339150752, 1699145892034145431535263959035460400524647/15330596673476209556526300110294678301504,
    10304269482749036465801572963184705930585/5110198891158736518842100036764892767168, -139303881168314860935091753420340995707361/10220397782317473037684200073529785534336, -2362581008421632798677844753985841884295/319387430697421032427631252297805797948,
    161050313548656916782848596947389100237937/30661193346952419113052600220589356603008, 246138160706226329274168015587250706199/2555099445579368259421050018382446383584, -1537591659535452244523882109347880090809/3832649168369052389131575027573669575376,
    269374613982284129768041827047300038193/7665298336738104778263150055147339150752, -170250288733948799546096607895655606715/5110198891158736518842100036764892767168, 390657133119746383414971153338658562231/15330596673476209556526300110294678301504,
    82412475210152733583182093735355811537/61322386693904838226105200441178713206016, -24588664259734105347939301259641499995/5110198891158736518842100036764892767168, 58023857935234130012609707820106265783/61322386693904838226105200441178713206016]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in


theorem sextic_root_check : composeMod reducedCoefficients sexticCoefficients sexticRootImage = [] := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem sextic_fixed_check :
    composeMod reducedCoefficients sexticRootImage quarticGeneratorImage = sexticRootImage := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem sextic_normalizer_check :
    composeMod reducedCoefficients sexticRootImage normalizerImage =
      add [1] (scale (-1) sexticRootImage) := by
  decide +kernel

end MO404462Q1.QuarticCertificate

end

section

/-! A polynomial certificate for the cyclic quartic extension underlying
the Hecke factor of the target zeta function. -/

namespace MO404462Q1

open Polynomial PolynomialCertificate QuarticCertificate OMA.S_mo_404462

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

namespace QuarticExtensionLocal
end QuarticExtensionLocal
open QuarticExtensionLocal

private abbrev QuarticExtensionLocal.K := AdjoinRoot definingPolynomial

private theorem coeff_polynomial (v : List ℚ) (n : ℕ) :
    (polynomial v).coeff n = v.getD n 0 := by
  induction v generalizing n with
  | nil => simp [polynomial]
  | cons a v ih =>
    cases n with
    | zero => simp [polynomial]
    | succ n => simp [polynomial, coeff_X_mul, ih]

private theorem natDegree_polynomial_le (v : List ℚ) :
    (polynomial v).natDegree ≤ v.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_polynomial, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private abbrev Q := polynomial reducedCoefficients
private abbrev R := AdjoinRoot Q

private theorem Q_degree : Q.natDegree = 24 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_polynomial_le _
  · rw [coeff_polynomial]
    decide

private theorem Q_monic : Q.Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, Q_degree, coeff_polynomial]
  decide

local instance : Nontrivial R := AdjoinRoot.nontrivial Q
  (by rw [degree_eq_natDegree Q_monic.ne_zero, Q_degree]; decide)

local instance : Module.Finite ℚ R := Q_monic.finite_adjoinRoot

private def ev (v : List ℚ) : R := aeval (AdjoinRoot.root Q) (polynomial v)

private theorem Q_root : aeval (AdjoinRoot.root Q) Q = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

private theorem ev_comp (f v : List ℚ) :
    ev (composeMod reducedCoefficients f v) = aeval (ev v) (polynomial f) :=
  aeval_composeMod Q_root f v

private theorem ev_identity : ev [0, 1] = AdjoinRoot.root Q := by
  simp [ev, polynomial]

private def originalToReduced : K ≃ₐ[ℚ] R := by
  let f := AdjoinRoot.liftAlgHom definingPolynomial (Algebra.ofId ℚ R) (ev originalGenerator)
    (polynomial_targetCoefficients ▸ zero_of_composeMod original_root_check Q_root)
  have hdim : Module.finrank ℚ K = Module.finrank ℚ R := by
    exact (finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree).trans
      (finrank_quotient_span_eq_natDegree.trans Q_degree).symm
  exact AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hdim).mp f.injective⟩

private def substitution (v : List ℚ)
    (hv : composeMod reducedCoefficients reducedCoefficients v = []) : R →ₐ[ℚ] R :=
  AdjoinRoot.liftAlgHom Q (Algebra.ofId ℚ R) (ev v) (zero_of_composeMod hv Q_root)

private theorem substitution_root (v : List ℚ) (hv) :
    substitution v hv (AdjoinRoot.root Q) = ev v :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem substitution_eval (v : List ℚ) (hv) (w : List ℚ) :
    substitution v hv (ev w) = ev (composeMod reducedCoefficients w v) := by
  rw [ev_comp]
  change substitution v hv (aeval (AdjoinRoot.root Q) (polynomial w)) = _
  rw [← aeval_algHom_apply, substitution_root]

private def a := substitution quarticGeneratorImage quartic_root_check
private def b := substitution normalizerImage normalizer_root_check

private theorem a_square_root : (a ^ 2 : R →ₐ[ℚ] R) (AdjoinRoot.root Q) = ev squareImage := by
  change a (a (AdjoinRoot.root Q)) = _
  rw [a, substitution_root, substitution_eval, quartic_square_check]

private theorem a_four : a ^ 4 = 1 := by
  apply AdjoinRoot.algHom_ext
  change (a ^ 2 : R →ₐ[ℚ] R) ((a ^ 2 : R →ₐ[ℚ] R) (AdjoinRoot.root Q)) = AdjoinRoot.root Q
  rw [a_square_root]
  change (a ^ 2 : R →ₐ[ℚ] R) (aeval (AdjoinRoot.root Q) (polynomial squareImage)) = _
  rw [← aeval_algHom_apply, a_square_root, ← ev_comp, square_square_check, ev_identity]

private theorem a_square_ne_one : a ^ 2 ≠ 1 := by
  intro h
  have hval := a_square_root
  rw [h] at hval
  change AdjoinRoot.root Q = ev squareImage at hval
  have he : aeval (AdjoinRoot.root Q) (polynomial squareImage - X) = 0 := by
    rw [map_sub, aeval_X]
    exact sub_eq_zero.mpr hval.symm
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at he
  have hbound : (polynomial squareImage - X).natDegree ≤ 23 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (natDegree_polynomial_le _) (by simp))
  have hn : polynomial squareImage - X ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hz
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, sub_zero, Polynomial.coeff_zero,
      coeff_polynomial] at hc
    exact (by decide +kernel : squareImage.getD 0 0 ≠ 0) hc
  have hh := (Polynomial.natDegree_le_of_dvd he hn).trans hbound
  rw [Q_degree] at hh
  omega

private theorem b_square : b ^ 2 = a ^ 2 := by
  apply AdjoinRoot.algHom_ext
  rw [a_square_root]
  change b (b (AdjoinRoot.root Q)) = _
  rw [b, substitution_root, substitution_eval, normalizer_square_check]

private theorem a_b_a : a * b * a = b := by
  apply AdjoinRoot.algHom_ext
  change a (b (a (AdjoinRoot.root Q))) = b (AdjoinRoot.root Q)
  rw [a, b, substitution_root, substitution_eval, substitution_eval, substitution_root,
    quartic_inversion_check]

private def automorphism (f : R →ₐ[ℚ] R) (h : f ^ 4 = 1) : R ≃ₐ[ℚ] R :=
  AlgEquiv.ofAlgHom f (f ^ 3)
    (show f * f ^ 3 = 1 by rw [← pow_succ', h])
    (show f ^ 3 * f = 1 by rw [← pow_succ, h])

private def reducedQuarticGenerator : R ≃ₐ[ℚ] R := automorphism a a_four

private def reducedQuarticNormalizer : R ≃ₐ[ℚ] R :=
  automorphism b (by rw [show 4 = 2 * 2 from rfl, pow_mul, b_square, ← pow_mul, a_four])

/-- A generator of the cyclic order-four subgroup of the target automorphism group. -/
def quarticGenerator : K ≃ₐ[ℚ] K :=
  originalToReduced.symm.autCongr reducedQuarticGenerator

/-- An automorphism that inverts the generator under conjugation. -/
def quarticNormalizer : K ≃ₐ[ℚ] K :=
  originalToReduced.symm.autCongr reducedQuarticNormalizer

theorem quarticGenerator_order : orderOf quarticGenerator = 4 := by
  have h := originalToReduced.symm.autCongr.orderOf_eq reducedQuarticGenerator
  rw [quarticGenerator, h]
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1)
    (fun h => a_square_ne_one (congrArg AlgEquiv.toAlgHom h))
    (AlgEquiv.coe_toAlgHom_injective a_four)

theorem quarticNormalizer_pow_four : quarticNormalizer ^ 4 = 1 := by
  have h : reducedQuarticNormalizer ^ 4 = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    change b ^ 4 = 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, b_square, ← pow_mul, a_four]
  unfold quarticNormalizer
  rw [← map_pow, h, map_one]

theorem quarticNormalizer_inversion :
    quarticNormalizer * quarticGenerator * quarticNormalizer⁻¹ = quarticGenerator⁻¹ := by
  have h : reducedQuarticGenerator * reducedQuarticNormalizer * reducedQuarticGenerator =
      reducedQuarticNormalizer := AlgEquiv.coe_toAlgHom_injective a_b_a
  have he := congrArg originalToReduced.symm.autCongr h
  simp only [map_mul] at he
  change quarticGenerator * quarticNormalizer * quarticGenerator = quarticNormalizer at he
  calc
    _ = quarticGenerator⁻¹ * (quarticGenerator * quarticNormalizer * quarticGenerator) *
        quarticNormalizer⁻¹ := by group
    _ = _ := by rw [he, mul_inv_cancel_right]

/-- The fixed field of the verified order-four subgroup. -/
def QuarticBase : IntermediateField ℚ K :=
  IntermediateField.fixedField (Subgroup.zpowers quarticGenerator)

/-- The quadratic intermediate fixed field for the Hecke factorization. -/
def QuadraticFixedField : IntermediateField ℚ K :=
  IntermediateField.fixedField (Subgroup.zpowers (quarticGenerator ^ 2))

theorem quarticBase_relDegree : Module.finrank QuarticBase K = 4 := by
  rw [QuarticBase, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
    quarticGenerator_order]

theorem quarticBase_degree : Module.finrank ℚ QuarticBase = 6 := by
  have h := Module.finrank_mul_finrank ℚ QuarticBase K
  have hK : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  rw [quarticBase_relDegree, hK] at h
  omega

theorem quadraticFixedField_relDegree : Module.finrank QuadraticFixedField K = 2 := by
  rw [QuadraticFixedField, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
    orderOf_pow, quarticGenerator_order]
  decide

theorem quadraticFixedField_degree : Module.finrank ℚ QuadraticFixedField = 12 := by
  have h := Module.finrank_mul_finrank ℚ QuadraticFixedField K
  have hK : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  rw [quadraticFixedField_relDegree, hK] at h
  omega

instance : IsGalois QuarticBase K :=
  IsGalois.of_fixed_field K (Subgroup.zpowers quarticGenerator)

instance : IsCyclic (K ≃ₐ[QuarticBase] K) :=
  (IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers quarticGenerator)).isCyclic.mp inferInstance


theorem quarticNormalizer_mem_normalizer :
    quarticNormalizer ∈ Subgroup.normalizer (Subgroup.zpowers quarticGenerator : Set (K ≃ₐ[ℚ] K)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers (quarticNormalizer * quarticGenerator * quarticNormalizer⁻¹) =
    Subgroup.zpowers quarticGenerator
  rw [quarticNormalizer_inversion, Subgroup.zpowers_inv]

private theorem normalizer_maps_fixedField (H : Subgroup (K ≃ₐ[ℚ] K))
    (b : K ≃ₐ[ℚ] K) (hb : b ∈ Subgroup.normalizer (H : Set (K ≃ₐ[ℚ] K))) (x : IntermediateField.fixedField H) :
    b x ∈ IntermediateField.fixedField H := by
  apply (IntermediateField.mem_fixedField_iff H _).2
  intro u hu
  have hbu := (Subgroup.mem_normalizer_iff''.mp hb u).mp hu
  have hx := (IntermediateField.mem_fixedField_iff H _).mp x.property _ hbu
  calc
    u (b x) = b ((b⁻¹ * u * b) x) := by
      change (u * b) (x : K) = (b * (b⁻¹ * u * b)) (x : K)
      congr 1
      group
    _ = b x := congrArg b hx

/-- The automorphism of the sextic fixed field that transports the quartic
character to its inverse under Artin reciprocity. -/
def quarticBaseNormalizer : QuarticBase ≃ₐ[ℚ] QuarticBase :=
  RingEquiv.toRatAlgEquiv {
    toFun x := ⟨quarticNormalizer x,
      normalizer_maps_fixedField _ _ quarticNormalizer_mem_normalizer x⟩
    invFun x := ⟨quarticNormalizer⁻¹ x,
      normalizer_maps_fixedField _ _ (inv_mem quarticNormalizer_mem_normalizer) x⟩
    left_inv x := Subtype.ext (quarticNormalizer.symm_apply_apply x)
    right_inv x := Subtype.ext (quarticNormalizer.apply_symm_apply x)
    map_mul' x y := Subtype.ext (map_mul quarticNormalizer (x : K) (y : K))
    map_add' x y := Subtype.ext (map_add quarticNormalizer (x : K) (y : K)) }

@[simp]
theorem quarticBaseNormalizer_apply (x : QuarticBase) :
    (quarticBaseNormalizer x : K) = quarticNormalizer x := rfl



/-- A root of the explicit sextic in the fixed field.  The normalizer sends
this root to its quadratic conjugate over the cubic subfield. -/
theorem sextic_root_in_quarticBase :
    ∃ θ : QuarticBase, aeval θ (polynomial sexticCoefficients) = 0 ∧
      quarticBaseNormalizer θ = 1 - θ := by
  let w := originalToReduced.symm (ev sexticRootImage)
  have hw : quarticGenerator w = w := by
    change originalToReduced.symm (reducedQuarticGenerator (originalToReduced w)) = w
    rw [show originalToReduced w = ev sexticRootImage from
      originalToReduced.apply_symm_apply _]
    change originalToReduced.symm (a (ev sexticRootImage)) =
      originalToReduced.symm (ev sexticRootImage)
    rw [a, substitution_eval, sextic_fixed_check]
  have hwM : w ∈ QuarticBase := by
    apply (IntermediateField.mem_fixedField_iff _ _).2
    have hle : Subgroup.zpowers quarticGenerator ≤ MulAction.stabilizer (K ≃ₐ[ℚ] K) w :=
      Subgroup.zpowers_le.mpr hw
    exact fun g hg => hle hg
  let θ : QuarticBase := ⟨w, hwM⟩
  have hθ : aeval θ (polynomial sexticCoefficients) = 0 := by
    apply (algebraMap QuarticBase K).injective
    rw [← aeval_algebraMap_apply K, map_zero]
    apply originalToReduced.injective
    rw [← aeval_algHom_apply, map_zero]
    change aeval (originalToReduced w) (polynomial sexticCoefficients) = 0
    rw [show originalToReduced w = ev sexticRootImage from originalToReduced.apply_symm_apply _,
      ← ev_comp, sextic_root_check]
    simp [ev, polynomial]
  have hn : quarticBaseNormalizer θ = 1 - θ := by
    apply Subtype.ext
    change quarticNormalizer w = 1 - w
    change originalToReduced.symm (reducedQuarticNormalizer (originalToReduced w)) = 1 - w
    rw [show originalToReduced w = ev sexticRootImage from originalToReduced.apply_symm_apply _]
    change originalToReduced.symm (b (ev sexticRootImage)) =
      1 - originalToReduced.symm (ev sexticRootImage)
    rw [b, substitution_eval, sextic_normalizer_check]
    simp [ev, polynomial_add, polynomial_scale, polynomial, sub_eq_add_neg]
  exact ⟨θ, hθ, hn⟩

end
end MO404462Q1

end

section

/-! The target's cyclic quartic extension is unramified at all finite
places.  The discriminants are bounded using its cyclic cubic subfield. -/

namespace MO404462Q1

open Polynomial NumberField OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Irreducible (cubic : ℚ[X])) := ⟨cubic_irreducible⟩

namespace QuarticDiscriminantLocal
end QuarticDiscriminantLocal
open QuarticDiscriminantLocal

private abbrev QuarticDiscriminantLocal.K := AdjoinRoot definingPolynomial
private abbrev QuarticDiscriminantLocal.C := AdjoinRoot (cubic : ℚ[X])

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

end

section

/-! Arithmetic Frobenius and the primitive quartic character for the
concrete cyclic extension. -/

namespace MO404462Q1

open Polynomial NumberField IsDedekindDomain OMA.S_mo_404462
open scoped NumberField Pointwise

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

def quarticPrimePermutation :
    HeightOneSpectrum (𝓞 QuarticBase) ≃ HeightOneSpectrum (𝓞 QuarticBase) :=
  HeightOneSpectrum.equivOfRingEquiv
    (RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv)

@[simp]
theorem quarticPrimePermutation_norm (p : HeightOneSpectrum (𝓞 QuarticBase)) :
    Ideal.absNorm (quarticPrimePermutation p).asIdeal = Ideal.absNorm p.asIdeal := by
  let e := RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv
  have hm : (quarticPrimePermutation p).asIdeal = p.asIdeal.map (e : 𝓞 QuarticBase →+* 𝓞 QuarticBase) :=
    Ideal.comap_symm e
  simp only [idealAbsNorm_eq_natCard]
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ e hm).toEquiv).symm

namespace QuarticFrobeniusLocal
end QuarticFrobeniusLocal
open QuarticFrobeniusLocal

private abbrev QuarticFrobeniusLocal.K := AdjoinRoot definingPolynomial
private abbrev QuarticFrobeniusLocal.M := QuarticBase
private abbrev QuarticFrobeniusLocal.G := K ≃ₐ[M] K
private abbrev QuarticFrobeniusLocal.H := Subgroup.zpowers quarticGenerator

private def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private theorem iUnit_order : orderOf iUnit = 4 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    have he := congrArg (fun u : ℂˣ => (u : ℂ)) h
    change Complex.I^2 = 1 at he
    rw [Complex.I_sq] at he
    norm_num at he
  · apply Units.ext
    change Complex.I^4 = 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num

private theorem exponent_exists (g : H) : ∃ n : ℕ, quarticGenerator ^ n = (g : K ≃ₐ[ℚ] K) :=
  (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr g.property)

private def subgroupCharacterValue (g : H) : ℂˣ :=
  iUnit ^ (exponent_exists g).choose

private theorem subgroupCharacterValue_of_pow (g : H) {n : ℕ}
    (h : quarticGenerator ^ n = (g : K ≃ₐ[ℚ] K)) :
    subgroupCharacterValue g = iUnit ^ n := by
  have he := (exponent_exists g).choose_spec.trans h.symm
  have hm := pow_eq_pow_iff_modEq.mp he
  rw [quarticGenerator_order] at hm
  change iUnit ^ (exponent_exists g).choose = iUnit ^ n
  apply pow_eq_pow_iff_modEq.mpr
  rw [iUnit_order]
  exact hm

private def subgroupCharacter : H →* ℂˣ where
  toFun := subgroupCharacterValue
  map_one' := (subgroupCharacterValue_of_pow 1 (n := 0) (by simp)).trans (pow_zero _)
  map_mul' g h := by
    obtain ⟨n, hn⟩ := exponent_exists g
    obtain ⟨m, hm⟩ := exponent_exists h
    rw [subgroupCharacterValue_of_pow g hn, subgroupCharacterValue_of_pow h hm, ← pow_add]
    apply subgroupCharacterValue_of_pow
    rw [pow_add, hn, hm]
    rfl

private theorem subgroupCharacter_injective : Function.Injective subgroupCharacter := by
  intro g h he
  obtain ⟨n, hn⟩ := exponent_exists g
  obtain ⟨m, hm⟩ := exponent_exists h
  change subgroupCharacterValue g = subgroupCharacterValue h at he
  rw [subgroupCharacterValue_of_pow g hn, subgroupCharacterValue_of_pow h hm] at he
  have hd := pow_eq_pow_iff_modEq.mp he
  rw [iUnit_order] at hd
  have hp : quarticGenerator ^ n = quarticGenerator ^ m := by
    apply pow_eq_pow_iff_modEq.mpr
    rw [quarticGenerator_order]
    exact hd
  exact Subtype.ext (hn.symm.trans (hp.trans hm))

/-- The faithful character sending the generator of the quartic group to i. -/
def quarticGaloisCharacter : G →* ℂˣ :=
  subgroupCharacter.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.toMonoidHom

theorem quarticGaloisCharacter_injective : Function.Injective quarticGaloisCharacter :=
  subgroupCharacter_injective.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.injective

private def frobAtTop (q : HeightOneSpectrum (𝓞 K)) : G :=
  let : Finite ((𝓞 K) ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  arithFrobAt (𝓞 M) G q.asIdeal

private theorem frobAtTop_spec (q : HeightOneSpectrum (𝓞 K)) :
    IsArithFrobAt (𝓞 M) (frobAtTop q) q.asIdeal := by
  let : Finite ((𝓞 K) ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  exact IsArithFrobAt.arithFrobAt (𝓞 M) G q.asIdeal

private def primeAbove (p : HeightOneSpectrum (𝓞 M)) : Ideal.primesOver p.asIdeal (𝓞 K) :=
  Classical.choice (Ideal.nonempty_primesOver p.asIdeal)

private def primeAboveSpectrum (p : HeightOneSpectrum (𝓞 M)) : HeightOneSpectrum (𝓞 K) :=
  ⟨(primeAbove p).1, (primeAbove p).2.1,
    Ideal.ne_bot_of_mem_primesOver p.ne_bot (primeAbove p).2⟩

/-- Arithmetic Frobenius of a finite prime of the sextic field. -/
def quarticFrobenius (p : HeightOneSpectrum (𝓞 M)) : G :=
  frobAtTop (primeAboveSpectrum p)

set_option maxHeartbeats 1000000 in
theorem quarticFrobenius_eq_of_liesOver (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) (hq : q.asIdeal.LiesOver p.asIdeal) :
    quarticFrobenius p = frobAtTop q := by
  let q₀ := primeAboveSpectrum p
  let : Finite ((𝓞 K) ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  let : Finite ((𝓞 K) ⧸ q₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q₀.ne_bot
  have hq₀ : q₀.asIdeal.LiesOver p.asIdeal := (primeAbove p).2.2
  have he := isConj_arithFrobAt (R := 𝓞 M) (G := G) (Q := q₀.asIdeal) q.asIdeal
    (hq₀.over.symm.trans hq.over)
  obtain ⟨t, ht⟩ := isConj_iff.mp he
  change t * frobAtTop q₀ * t⁻¹ = frobAtTop q at ht
  rw [mul_comm' t (frobAtTop q₀), mul_inv_cancel_right] at ht
  exact ht

/-- The Frobenius of a base prime acts by its residue-field cardinality power
at any extension prime above it. -/
theorem quarticFrobenius_spec (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) (h : q.asIdeal.LiesOver p.asIdeal) :
    IsArithFrobAt (𝓞 M) (quarticFrobenius p) q.asIdeal := by
  rw [quarticFrobenius_eq_of_liesOver p q h]
  exact frobAtTop_spec q

set_option maxHeartbeats 1000000 in
theorem orderOf_arithFrobAt_of_unramified
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (p : HeightOneSpectrum (𝓞 F)) (q : HeightOneSpectrum (𝓞 L))
    [hqp : q.asIdeal.LiesOver p.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) q.asIdeal]
    {g : L ≃ₐ[F] L} (hg : IsArithFrobAt (𝓞 F) g q.asIdeal) :
    orderOf g = q.asIdeal.inertiaDeg (𝓞 F) := by
  let P := p.asIdeal
  let Q := q.asIdeal
  let G := L ≃ₐ[F] L
  let : Finite ((𝓞 F) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let : Finite ((𝓞 L) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  let : Field ((𝓞 F) ⧸ P) := Ideal.Quotient.field P
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype ((𝓞 F) ⧸ P) := Fintype.ofFinite _
  have hi : Q.inertia G = ⊥ := by
    apply (Subgroup.eq_bot_iff_card _).mpr
    rw [Ideal.card_inertia_eq_ramificationIdxIn P Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q G]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  let d : MulAction.stabilizer G Q := ⟨g, hg.mem_stabilizer⟩
  let φ := Ideal.Quotient.stabilizerHom Q P G
  have hφ : φ d = FiniteField.frobeniusAlgEquivOfAlgebraic
      ((𝓞 F) ⧸ P) ((𝓞 L) ⧸ Q) := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk Q (g • x) =
      Ideal.Quotient.mk Q x ^ Fintype.card ((𝓞 F) ⧸ P)
    have hx := hg.mk_apply x
    rw [show Q.under (𝓞 F) = P from hqp.over.symm, Nat.card_eq_fintype_card] at hx
    exact hx
  have horder : orderOf g = orderOf (φ d) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    rw [← map_pow]
    change g ^ n = 1 ↔ d ^ n ∈ φ.ker
    rw [Ideal.Quotient.ker_stabilizerHom, ← Ideal.coe_mem_inertia, hi]
    rfl
  change orderOf g = Q.inertiaDeg (𝓞 F)
  rw [horder, hφ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact (Ideal.inertiaDeg_eq_of_isMaximal P Q).symm

theorem quarticFrobenius_order (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) [q.asIdeal.LiesOver p.asIdeal] :
    orderOf (quarticFrobenius p) = q.asIdeal.inertiaDeg (𝓞 M) := by
  let : Algebra.IsUnramifiedAt (𝓞 M) q.asIdeal := quarticBase_isUnramifiedAt _
  exact orderOf_arithFrobAt_of_unramified M K p q (quarticFrobenius_spec p q inferInstance)

/-- The value of the primitive quartic character at a finite prime. -/
def quarticArtinPrimeValue (p : HeightOneSpectrum (𝓞 M)) : ℂ :=
  quarticGaloisCharacter (quarticFrobenius p)

set_option maxHeartbeats 1200000 in
theorem quarticArtinPrimeValue_order (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) [q.asIdeal.LiesOver p.asIdeal] :
    orderOf (quarticArtinPrimeValue p) = q.asIdeal.inertiaDeg (𝓞 M) := by
  calc
    orderOf (quarticArtinPrimeValue p) =
        orderOf (quarticGaloisCharacter (quarticFrobenius p)) :=
      by simpa only [quarticArtinPrimeValue, Units.coeHom_apply] using
        orderOf_injective (Units.coeHom ℂ) Units.val_injective
          (quarticGaloisCharacter (quarticFrobenius p))
    _ = orderOf (quarticFrobenius p) :=
      orderOf_injective quarticGaloisCharacter quarticGaloisCharacter_injective _
    _ = q.asIdeal.inertiaDeg (𝓞 M) := quarticFrobenius_order p q

theorem quarticArtinPrimeValue_norm (p : HeightOneSpectrum (𝓞 M)) :
    ‖quarticArtinPrimeValue p‖ = 1 := by
  exact IsOfFinOrder.norm_eq_one
    (((Units.coeHom ℂ).comp quarticGaloisCharacter).isOfFinOrder
      (isOfFinOrder_of_finite (quarticFrobenius p)))



private theorem normalizer_conjugates_galois (g : G) (x : K) :
    (g⁻¹ : G) (quarticNormalizer x) = quarticNormalizer (g x) := by
  let e : H ≃* G := IntermediateField.subgroupEquivAlgEquiv H
  obtain ⟨t, rfl⟩ := e.surjective g
  have he (u : H) (y : K) : e u y = (u : K ≃ₐ[ℚ] K) y := rfl
  rw [← e.map_inv, he, he]
  obtain ⟨n, hn⟩ := exponent_exists t
  have hb : quarticNormalizer * (quarticGenerator ^ n) * quarticNormalizer⁻¹ =
      (quarticGenerator ^ n)⁻¹ := by
    change MulAut.conj quarticNormalizer (quarticGenerator ^ n) = _
    rw [map_pow]
    change (quarticNormalizer * quarticGenerator * quarticNormalizer⁻¹) ^ n = _
    rw [quarticNormalizer_inversion, inv_pow]
  have hc : ((quarticGenerator ^ n)⁻¹) * quarticNormalizer =
      quarticNormalizer * (quarticGenerator ^ n) := by
    rw [← hb]
    group
  change ((t : K ≃ₐ[ℚ] K)⁻¹ * quarticNormalizer) x =
    (quarticNormalizer * (t : K ≃ₐ[ℚ] K)) x
  rw [← hn, hc]

private def topNormalizerIntegers := RingOfIntegers.mapRingEquiv quarticNormalizer.toRingEquiv

private def baseNormalizerIntegers := RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv

private def topPrimePermutation :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K) :=
  HeightOneSpectrum.equivOfRingEquiv topNormalizerIntegers

private theorem topPrimePermutation_liesOver (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) (h : q.asIdeal.LiesOver p.asIdeal) :
    (topPrimePermutation q).asIdeal.LiesOver (quarticPrimePermutation p).asIdeal := by
  have hc : topNormalizerIntegers.symm.toRingHom.comp (algebraMap (𝓞 M) (𝓞 K)) =
      (algebraMap (𝓞 M) (𝓞 K)).comp baseNormalizerIntegers.symm.toRingHom := by
    ext x
    rfl
  constructor
  change p.asIdeal.comap baseNormalizerIntegers.symm.toRingHom =
    (q.asIdeal.comap topNormalizerIntegers.symm.toRingHom).comap (algebraMap (𝓞 M) (𝓞 K))
  rw [Ideal.comap_comap, hc, ← Ideal.comap_comap, ← Ideal.under, ← h.over]

private theorem unramified_frob_eq (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) [hqp : q.asIdeal.LiesOver p.asIdeal]
    {g h : G} (hg : IsArithFrobAt (𝓞 M) g q.asIdeal) (hh : IsArithFrobAt (𝓞 M) h q.asIdeal) :
    g = h := by
  let : Algebra.IsUnramifiedAt (𝓞 M) q.asIdeal := quarticBase_isUnramifiedAt q.asIdeal
  have hi : q.asIdeal.inertia G = ⊥ := by
    apply (Subgroup.eq_bot_iff_card _).mpr
    rw [Ideal.card_inertia_eq_ramificationIdxIn p.asIdeal q.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q.asIdeal G]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hm := hg.mul_inv_mem_inertia hh
  rw [hi, Subgroup.mem_bot] at hm
  exact mul_inv_eq_one.mp hm

set_option maxHeartbeats 1200000 in
theorem quarticFrobenius_inversion (p : HeightOneSpectrum (𝓞 M)) :
    quarticFrobenius (quarticPrimePermutation p) = (quarticFrobenius p)⁻¹ := by
  let q := primeAboveSpectrum p
  let q' := topPrimePermutation q
  let p' := quarticPrimePermutation p
  have hq : q.asIdeal.LiesOver p.asIdeal := (primeAbove p).2.2
  let : q'.asIdeal.LiesOver p'.asIdeal := topPrimePermutation_liesOver p q hq
  have hp' : q'.asIdeal.under (𝓞 M) = p'.asIdeal :=
    (show q'.asIdeal.LiesOver p'.asIdeal from inferInstance).over.symm
  have hcard : Nat.card ((𝓞 M) ⧸ q'.asIdeal.under (𝓞 M)) =
      Nat.card ((𝓞 M) ⧸ q.asIdeal.under (𝓞 M)) := by
    rw [hp', hq.over.symm, ← idealAbsNorm_eq_natCard, ← idealAbsNorm_eq_natCard]
    exact quarticPrimePermutation_norm p
  change quarticFrobenius p' = (frobAtTop q)⁻¹
  rw [quarticFrobenius_eq_of_liesOver p' q' inferInstance]
  apply unramified_frob_eq p' q' (frobAtTop_spec q')
  intro x
  have hsmul : topNormalizerIntegers
      (frobAtTop q • topNormalizerIntegers.symm x) = (frobAtTop q)⁻¹ • x := by
    apply RingOfIntegers.ext
    change quarticNormalizer (frobAtTop q (quarticNormalizer.symm (x : K))) =
      (frobAtTop q)⁻¹ (x : K)
    have h := normalizer_conjugates_galois (frobAtTop q) (quarticNormalizer.symm (x : K))
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  change (frobAtTop q)⁻¹ • x - x ^ Nat.card ((𝓞 M) ⧸ q'.asIdeal.under (𝓞 M))
    ∈ q.asIdeal.comap topNormalizerIntegers.symm.toRingHom
  let n := Nat.card ((𝓞 M) ⧸ q.asIdeal.under (𝓞 M))
  have hxpow : x ^ n = topNormalizerIntegers (topNormalizerIntegers.symm x ^ n) := by
    rw [map_pow, RingEquiv.apply_symm_apply]
  rw [hcard, ← hsmul, hxpow, ← map_sub, Ideal.mem_comap]
  change topNormalizerIntegers.symm (topNormalizerIntegers
    (frobAtTop q • topNormalizerIntegers.symm x - topNormalizerIntegers.symm x ^ n)) ∈ q.asIdeal
  rw [RingEquiv.symm_apply_apply]
  exact frobAtTop_spec q (topNormalizerIntegers.symm x)

theorem quarticArtinPrimeValue_inversion (p : HeightOneSpectrum (𝓞 M)) :
    quarticArtinPrimeValue (quarticPrimePermutation p) = (quarticArtinPrimeValue p)⁻¹ := by
  simp only [quarticArtinPrimeValue, quarticFrobenius_inversion, map_inv, Units.val_inv_eq_inv_val]


theorem quarticArtinPrimeValue_pow_four (p : HeightOneSpectrum (𝓞 M)) :
    quarticArtinPrimeValue p ^ 4 = 1 := by
  have hcard : Nat.card G = 4 :=
    (IsGaloisGroup.card_eq_finrank G M K).trans quarticBase_relDegree
  have hp : quarticFrobenius p ^ 4 = 1 := hcard ▸ pow_card_eq_one'
  let χ := (Units.coeHom ℂ).comp quarticGaloisCharacter
  change χ (quarticFrobenius p) ^ 4 = 1
  rw [← map_pow, hp, map_one]
end
end MO404462Q1

end

section

/-! The two reciprocal quartic Euler products agree by reindexing the primes. -/

namespace MO404462Q1

open NumberField IsDedekindDomain OMA.S_mo_404462
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

/-- The Euler product of a prime character of the sextic fixed field. -/
def quarticEuler (χ : HeightOneSpectrum (𝓞 QuarticBase) → ℂ) (s : ℂ) : ℂ :=
  ∏' p : HeightOneSpectrum (𝓞 QuarticBase),
    (1 - χ p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹

theorem quarticEuler_inverse_eq (χ : HeightOneSpectrum (𝓞 QuarticBase) → ℂ)
    (hχ : ∀ p, χ (quarticPrimePermutation p) = (χ p)⁻¹) (s : ℂ) :
    quarticEuler (fun p => (χ p)⁻¹) s = quarticEuler χ s := by
  unfold quarticEuler
  rw [← quarticPrimePermutation.tprod_eq
    (fun p => (1 - χ p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)]
  apply tprod_congr
  intro p
  rw [hχ, quarticPrimePermutation_norm]

end
end MO404462Q1

end

section

/-! Regroup the Euler product in a tower by primes of the base field. -/

namespace MO404462Q1

open NumberField IsDedekindDomain
open scoped NumberField BigOperators

noncomputable section

private def primeFiberEquiv (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) :
    {q : HeightOneSpectrum (𝓞 L) // q.under (𝓞 K) = p} ≃
      {Q : Ideal (𝓞 L) // Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L)} where
  toFun q := ⟨q.1.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).2
    ⟨q.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal q.2).symm⟩⟩⟩
  invFun Q := by
    have h := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).1 Q.2
    exact ⟨⟨Q.1, h.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot h⟩,
      HeightOneSpectrum.ext h.2.over.symm⟩
  left_inv q := Subtype.ext (HeightOneSpectrum.ext rfl)
  right_inv Q := Subtype.ext rfl

/-- The full local factor at a prime of the base, including every prime above it. -/
def towerEulerFactor (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L), (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹

theorem towerEulerFactor_hasProd_of_prime_product (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {s Z : ℂ}
    (hprime : HasProd (fun q : HeightOneSpectrum (𝓞 L) =>
      (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s))⁻¹) Z) :
    HasProd (fun p : HeightOneSpectrum (𝓞 K) => towerEulerFactor K L p s)
      Z := by
  classical
  let u : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K) :=
    HeightOneSpectrum.under (𝓞 K)
  have h := (Equiv.sigmaFiberEquiv u).hasProd_iff.mpr
    hprime
  refine h.sigma fun p => ?_
  let e := primeFiberEquiv K L p
  let := Fintype.ofEquiv _ e.symm
  change HasProd
    (fun q : {q : HeightOneSpectrum (𝓞 L) // u q = p} =>
      (1 - (Ideal.absNorm q.1.asIdeal : ℂ) ^ (-s))⁻¹)
    (towerEulerFactor K L p s)
  unfold towerEulerFactor
  rw [← Finset.prod_coe_sort, ← Fintype.prod_equiv e
    (fun q => (1 - (Ideal.absNorm q.1.asIdeal : ℂ) ^ (-s))⁻¹)
    (fun q => (1 - (Ideal.absNorm (q : Ideal (𝓞 L)) : ℂ) ^ (-s))⁻¹) (fun q => rfl)]
  exact hasProd_fintype _

/-- In an unramified Galois extension, the regrouped factor depends only on
the common residue degree and the degree of the extension. -/
theorem towerEulerFactor_unramified (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [Algebra.IsUnramifiedAt (𝓞 K) q.asIdeal] (s : ℂ) :
    towerEulerFactor K L p s =
      ((1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ q.asIdeal.inertiaDeg (𝓞 K))⁻¹) ^
        (Module.finrank K L / q.asIdeal.inertiaDeg (𝓞 K)) := by
  classical
  let P := p.asIdeal
  let Q := q.asIdeal
  let G := L ≃ₐ[K] L
  let f := Q.inertiaDeg (𝓞 K)
  have he := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 K) (p := Q)
  have hcount := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 L) G
  rw [← IsDedekindDomain.coe_primesOverFinset p.ne_bot (𝓞 L), Set.ncard_coe_finset,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q G, he, one_mul,
    Ideal.inertiaDegIn_eq_inertiaDeg P Q G,
    IsGaloisGroup.card_eq_finrank G K L] at hcount
  have hf : 0 < f := by
    by_contra! hn
    have hzero : f = 0 := Nat.eq_zero_of_le_zero hn
    rw [show Q.inertiaDeg (𝓞 K) = 0 from hzero, mul_zero] at hcount
    exact Module.finrank_pos.ne' hcount.symm
  have hfactors : ∀ W ∈ IsDedekindDomain.primesOverFinset P (𝓞 L),
      (1 - (Ideal.absNorm W : ℂ)^(-s))⁻¹ =
        (1 - ((Ideal.absNorm P : ℂ)^(-s))^f)⁻¹ := by
    intro W hw
    obtain ⟨hp, ho⟩ := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).mp hw
    let : W.IsPrime := hp
    let : W.LiesOver P := ho
    have hW := Ideal.inertiaDeg_eq_of_isGaloisGroup P W Q G
    have hN : ((Ideal.absNorm P : ℕ) : ℂ)^f = (Ideal.absNorm W : ℂ) := by
      rw [show f = W.inertiaDeg (𝓞 K) from hW.symm, ← Nat.cast_pow,
        Ideal.absNorm_pow_inertiaDeg (p := P) (q := W) (R := 𝓞 K) (S := 𝓞 L)]
    have hpow : ((Ideal.absNorm P : ℂ)^(-s))^f = (Ideal.absNorm W : ℂ)^(-s) := by
      rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, hN]
    rw [hpow]
  unfold towerEulerFactor
  rw [Finset.prod_congr rfl hfactors, Finset.prod_const, ← hcount, Nat.mul_div_cancel _ hf]

end
end MO404462Q1

end

section

/-! Local Euler-factor identity for the primitive characters of a cyclic
group of order four and their quadratic quotient. -/

namespace MO404462Q1

open NumberField IsDedekindDomain
open scoped NumberField

noncomputable section

private theorem square_eq_neg_one_of_sq_sq {w : ℂ} (h : w^2 = 1) (h₁ : w ≠ 1) : w = -1 := by
  have hp : (w - 1) * (w + 1) = 0 := by linear_combination h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h₁))

/-- The two primitive quartic local factors are the quotient of the
degree-four and degree-two local factors. This identity covers all three
possible orders of an unramified Frobenius element. -/
theorem quartic_localEulerFactor (χ z : ℂ) (hχ : χ^4 = 1) :
    let f := orderOf χ
    let d := orderOf (χ^2)
    ((1 - z^f)⁻¹)^(4/f) =
      ((1 - z^d)⁻¹)^(2/d) * ((1 - χ*z)⁻¹ * (1 - χ⁻¹*z)⁻¹) := by
  have hfdiv : orderOf χ ∣ 4 := orderOf_dvd_of_pow_eq_one hχ
  have hfpos : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hχ⟩)
  have hfle := Nat.le_of_dvd (by decide : 0 < 4) hfdiv
  have hf : orderOf χ = 1 ∨ orderOf χ = 2 ∨ orderOf χ = 4 := by
    interval_cases orderOf χ <;> simp_all
  intro f d
  have hbase : (1 - z^f)^(4/f) =
      (1 - z^d)^(2/d) * ((1 - χ*z) * (1 - χ⁻¹*z)) := by
    change (1 - z^(orderOf χ))^(4/orderOf χ) =
      (1 - z^(orderOf (χ^2)))^(2/orderOf (χ^2)) * ((1 - χ*z) * (1 - χ⁻¹*z))
    rcases hf with hf | hf | hf
    · have h : χ = 1 := orderOf_eq_one_iff.mp hf
      rw [h]
      norm_num [orderOf_one]
      ring
    · have hsq : χ^2 = 1 := hf ▸ pow_orderOf_eq_one χ
      have hn : χ ≠ 1 := by intro h; simp [h] at hf
      have hm := square_eq_neg_one_of_sq_sq hsq hn
      rw [hf, hsq, orderOf_one, hm]
      norm_num
      ring
    · have hsq : χ^2 = -1 := by
        apply square_eq_neg_one_of_sq_sq
        · simpa only [← pow_mul] using hχ
        · intro h
          have hv := orderOf_dvd_of_pow_eq_one h
          rw [hf] at hv
          norm_num at hv
      have hi : χ⁻¹ = -χ := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination -hsq
      let : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hd : orderOf (χ ^ 2) = 2 := by
        rw [hsq]
        exact orderOf_eq_prime (by norm_num) (by norm_num)
      rw [hf, hd, hi]
      norm_num
      linear_combination (z^2 - z^4) * hsq
  simpa only [mul_inv, inv_pow] using congrArg (fun w : ℂ => w⁻¹) hbase

end
end MO404462Q1

end

section

/-! The degree-two subextension of the cyclic quartic tower. -/

namespace MO404462Q1

open Polynomial NumberField OMA.S_mo_404462
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

namespace QuadraticTowerLocal
end QuadraticTowerLocal
open QuadraticTowerLocal

private abbrev QuadraticTowerLocal.K := AdjoinRoot definingPolynomial

private theorem scalarTower_for_inclusion {F E : Type*} [Field F] [Field E] [Algebra F E]
    {S T : IntermediateField F E} (h : S ≤ T) :
    let : Algebra S T := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsScalarTower S T E := by
  let : Algebra S T := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : Algebra QuarticBase QuadraticFixedField :=
  (IntermediateField.inclusion quarticBase_le_quadraticFixedField).toRingHom.toAlgebra

instance : IsScalarTower QuarticBase QuadraticFixedField K :=
  scalarTower_for_inclusion quarticBase_le_quadraticFixedField

theorem quadraticFixedField_degree_over_quarticBase :
    Module.finrank QuarticBase QuadraticFixedField = 2 := by
  have h := Module.finrank_mul_finrank QuarticBase QuadraticFixedField K
  rw [quadraticFixedField_relDegree, quarticBase_relDegree] at h
  omega

instance : Algebra.IsQuadraticExtension QuarticBase QuadraticFixedField :=
  ⟨quadraticFixedField_degree_over_quarticBase⟩

instance : IsScalarTower ℚ QuarticBase QuadraticFixedField :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    ((IntermediateField.inclusion quarticBase_le_quadraticFixedField).commutes a).symm)

theorem quadraticFixedField_differentIdeal_eq_top :
    differentIdeal (𝓞 QuarticBase) (𝓞 QuadraticFixedField) = ⊤ := by
  have ht := quadraticFixedField_discr_natAbs
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow QuarticBase (𝓞 QuarticBase)
    QuadraticFixedField (𝓞 QuadraticFixedField), quarticBase_discr_natAbs,
    quadraticFixedField_degree_over_quarticBase, ← pow_mul] at ht
  apply Ideal.absNorm_eq_one_iff.mp
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 163^(4*2))
    (ht.trans (by rw [one_mul]))

theorem quadraticFixedField_isUnramifiedAt (q : Ideal (𝓞 QuadraticFixedField)) [q.IsMaximal] :
    Algebra.IsUnramifiedAt (𝓞 QuarticBase) q := by
  apply not_dvd_differentIdeal_iff.mp
  rw [quadraticFixedField_differentIdeal_eq_top]
  exact fun h => Ideal.IsMaximal.ne_top ‹q.IsMaximal› (top_unique (Ideal.dvd_iff_le.mp h))

end
end MO404462Q1

end

section

/-! Frobenius in the quadratic quotient of the cyclic quartic extension. -/

namespace MO404462Q1

open Polynomial OMA.S_mo_404462 NumberField IsDedekindDomain
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

namespace QuadraticFrobeniusLocal
end QuadraticFrobeniusLocal
open QuadraticFrobeniusLocal

private abbrev QuadraticFrobeniusLocal.K := AdjoinRoot definingPolynomial
private abbrev QuadraticFrobeniusLocal.M := QuarticBase
private abbrev T := QuadraticFixedField
private abbrev QuadraticFrobeniusLocal.G := K ≃ₐ[M] K
private abbrev QuadraticFrobeniusLocal.H := Subgroup.zpowers quarticGenerator

private theorem square_eq_one_iff_mem_even {G' : Type*} [Group G'] [Finite G']
    {a x : G'} (ha : orderOf a = 4) (hx : x ∈ Subgroup.zpowers a) :
    x ^ 2 = 1 ↔ x ∈ Subgroup.zpowers (a ^ 2) := by
  constructor
  · obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hx)
    intro h
    rw [← pow_mul] at h
    have hdvd := orderOf_dvd_of_pow_eq_one h
    rw [ha] at hdvd
    obtain ⟨j, hj⟩ := hdvd
    have he : n = 2 * j := by omega
    rw [he, pow_mul]
    exact Subgroup.npow_mem_zpowers _ _
  · intro h
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr h)
    have h4 : (a ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 from rfl, ← ha, pow_orderOf_eq_one]
    rw [pow_right_comm, h4, one_pow]

private theorem restrict_eq_one_iff (g : G) :
    AlgEquiv.restrictNormalHom T g = 1 ↔ g^2 = 1 := by
  let e : H ≃* G := IntermediateField.subgroupEquivAlgEquiv H
  obtain ⟨t, rfl⟩ := e.surjective g
  have ht (x : K) : e t x = (t : K ≃ₐ[ℚ] K) x := rfl
  have hk : AlgEquiv.restrictNormalHom T (e t) = 1 ↔
      (t : K ≃ₐ[ℚ] K) ∈ T.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have he := AlgEquiv.restrictNormal_commutes (e t) T (⟨x, hx⟩ : T)
      change algebraMap T K ((AlgEquiv.restrictNormalHom T (e t)) ⟨x, hx⟩) = e t x at he
      rw [h, AlgEquiv.one_apply, ht] at he
      exact he.symm
    · intro h
      ext1 x
      apply (algebraMap T K).injective
      rw [AlgEquiv.one_apply]
      change algebraMap T K ((e t).restrictNormal T x) = algebraMap T K x
      rw [AlgEquiv.restrictNormal_commutes, ht]
      exact h x x.property
  rw [hk, show T.fixingSubgroup = Subgroup.zpowers (quarticGenerator^2) from
    IntermediateField.fixingSubgroup_fixedField _]
  rw [← square_eq_one_iff_mem_even quarticGenerator_order t.property]
  constructor
  · intro h
    rw [← map_pow, ← map_one e]
    exact congrArg e (Subtype.ext h)
  · intro h
    rw [← map_pow, ← map_one e] at h
    exact congrArg Subtype.val (e.injective h)

private theorem restrictFrobenius_spec (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 T)) (w : HeightOneSpectrum (𝓞 K))
    [hq : q.asIdeal.LiesOver p.asIdeal] [hw : w.asIdeal.LiesOver q.asIdeal] :
    IsArithFrobAt (𝓞 M) (AlgEquiv.restrictNormalHom T (quarticFrobenius p)) q.asIdeal := by
  have hwp : w.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans w.asIdeal q.asIdeal p.asIdeal
  have h := quarticFrobenius_spec p w hwp
  intro x
  apply (Ideal.mem_of_liesOver w.asIdeal q.asIdeal _).mpr
  change algebraMap (𝓞 T) (𝓞 K)
    ((AlgEquiv.restrictNormalHom T (quarticFrobenius p)) • x -
      x ^ Nat.card ((𝓞 M) ⧸ q.asIdeal.under (𝓞 M))) ∈ w.asIdeal
  rw [map_sub, map_pow]
  have hcomm : algebraMap (𝓞 T) (𝓞 K)
      ((AlgEquiv.restrictNormalHom T (quarticFrobenius p)) • x) =
      quarticFrobenius p • (algebraMap (𝓞 T) (𝓞 K) x) := by
    apply RingOfIntegers.ext
    exact AlgEquiv.restrictNormal_commutes (quarticFrobenius p) T (x : T)
  rw [hcomm, hq.over.symm, hwp.over]
  exact h (algebraMap (𝓞 T) (𝓞 K) x)

private theorem orderOf_restrict_eq_sq (p : HeightOneSpectrum (𝓞 M)) :
    orderOf (AlgEquiv.restrictNormalHom T (quarticFrobenius p)) =
      orderOf (quarticArtinPrimeValue p ^ 2) := by
  let g := quarticFrobenius p
  let χ := (Units.coeHom ℂ).comp quarticGaloisCharacter
  have hχ : Function.Injective χ :=
    Units.val_injective.comp quarticGaloisCharacter_injective
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  change (AlgEquiv.restrictNormalHom T g)^n = 1 ↔ (χ g ^ 2)^n = 1
  rw [← map_pow, restrict_eq_one_iff]
  have he : (χ g ^ 2)^n = χ ((g^n)^2) := by
    rw [map_pow, map_pow, pow_right_comm]
  rw [he, ← map_one χ, hχ.eq_iff]

/-- In the quadratic fixed field the residue degree is the order of
the square of the quartic Artin value. -/
theorem quadraticFixedField_inertiaDeg (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 T)) (hq : q.asIdeal.LiesOver p.asIdeal) :
    q.asIdeal.inertiaDeg (𝓞 M) = orderOf (quarticArtinPrimeValue p ^ 2) := by
  obtain ⟨w⟩ := Ideal.nonempty_primesOver (R := 𝓞 T) (S := 𝓞 K) q.asIdeal
  let w₀ : HeightOneSpectrum (𝓞 K) :=
    ⟨w.1, w.2.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot w.2⟩
  let : w₀.asIdeal.LiesOver q.asIdeal := w.2.2
  let : q.asIdeal.LiesOver p.asIdeal := hq
  let : Algebra.IsUnramifiedAt (𝓞 M) q.asIdeal :=
    quadraticFixedField_isUnramifiedAt q.asIdeal
  exact (orderOf_arithFrobAt_of_unramified M T p q (restrictFrobenius_spec p q w₀)).symm.trans
    (orderOf_restrict_eq_sq p)

end
end MO404462Q1

end

section

/-! Local Frobenius factors for the quartic tower. -/

namespace MO404462Q1

open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

open OMA.S_mo_404462

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev K24 := AdjoinRoot definingPolynomial

private theorem exists_primeAbove_in_tower (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) :
    ∃ q : HeightOneSpectrum (𝓞 L), q.asIdeal.LiesOver p.asIdeal := by
  obtain ⟨q⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 L) p.asIdeal
  exact ⟨⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot q.2⟩, q.2.2⟩

/-- Euler factor over a prime of the sextic field, including the quadratic
fixed field and both primitive quartic characters. -/
theorem quartic_tower_local_identity (p : HeightOneSpectrum (𝓞 QuarticBase)) (s : ℂ) :
    towerEulerFactor QuarticBase K24 p s =
      towerEulerFactor QuarticBase QuadraticFixedField p s *
        ((1 - quarticArtinPrimeValue p * (Ideal.absNorm p.asIdeal : ℂ)^(-s))⁻¹ *
         (1 - (quarticArtinPrimeValue p)⁻¹ * (Ideal.absNorm p.asIdeal : ℂ)^(-s))⁻¹) := by
  obtain ⟨q, hq⟩ := exists_primeAbove_in_tower QuarticBase K24 p
  obtain ⟨r, hr⟩ := exists_primeAbove_in_tower QuarticBase QuadraticFixedField p
  let : q.asIdeal.LiesOver p.asIdeal := hq
  let : r.asIdeal.LiesOver p.asIdeal := hr
  let : Algebra.IsUnramifiedAt (𝓞 QuarticBase) q.asIdeal :=
    quarticBase_isUnramifiedAt q.asIdeal
  let : Algebra.IsUnramifiedAt (𝓞 QuarticBase) r.asIdeal :=
    quadraticFixedField_isUnramifiedAt r.asIdeal
  rw [towerEulerFactor_unramified QuarticBase K24 p q,
    towerEulerFactor_unramified QuarticBase QuadraticFixedField p r,
    quarticBase_relDegree, quadraticFixedField_degree_over_quarticBase,
    ← quarticArtinPrimeValue_order p q, quadraticFixedField_inertiaDeg p r hr]
  exact quartic_localEulerFactor _ _ (quarticArtinPrimeValue_pow_four p)

end
end MO404462Q1

end

section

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

end

section

/-! At each real place of the sextic base the quartic character is odd. -/

namespace MO404462Q1

open Polynomial OMA.S_mo_404462 NumberField NumberField.InfinitePlace
open scoped NumberField BigOperators Classical

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

namespace QuarticArchimedeanLocal
end QuarticArchimedeanLocal
open QuarticArchimedeanLocal

private abbrev QuarticArchimedeanLocal.K := AdjoinRoot definingPolynomial
private abbrev QuarticArchimedeanLocal.M := QuarticBase
private abbrev QuarticArchimedeanLocal.G := K ≃ₐ[M] K

theorem quarticBase_realPlaces : nrRealPlaces M = 6 := by
  let : IsTotallyReal M := quarticBase_isTotallyReal
  rw [← IsTotallyReal.finrank, quarticBase_degree]

/-- The quartic character of complex conjugation is the sign character at
each real embedding of the base. -/
theorem quarticCharacter_conjugation (φ : K →+* ℂ) :
    ∃ g : G, ComplexEmbedding.IsConj φ g ∧ (quarticGaloisCharacter g : ℂ) = -1 := by
  let : IsTotallyReal M := quarticBase_isTotallyReal
  let : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
    (definingPolynomial_signature definingPolynomial_irreducible).1
  have he : φ.comp (algebraMap M K) = (ComplexEmbedding.conjugate φ).comp (algebraMap M K) :=
    (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap M K)))).symm
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ
    (ComplexEmbedding.conjugate φ) he
  have hg : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  have hnr : ¬ ComplexEmbedding.IsReal φ := by
    intro hr
    have hc := IsTotallyComplex.isComplex (InfinitePlace.mk φ)
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr hc) (InfinitePlace.isReal_mk_iff.mpr hr)
  have hne : σ.symm ≠ 1 := (ComplexEmbedding.isConj_ne_one_iff hg).mpr hnr
  have ho := ComplexEmbedding.orderOf_isConj_two_of_ne_one hg hne
  let χ := (Units.coeHom ℂ).comp quarticGaloisCharacter
  have hs : χ σ.symm ^ 2 = 1 := by
    rw [← map_pow, ← ho, pow_orderOf_eq_one, map_one]
  have hv : χ σ.symm ≠ 1 := by
    intro h
    apply hne
    apply quarticGaloisCharacter_injective
    apply Units.val_injective
    simpa only [χ, MonoidHom.comp_apply, Units.coeHom_apply, map_one, Units.val_one] using h
  have hp : (χ σ.symm - 1) * (χ σ.symm + 1) = 0 := by linear_combination hs
  exact ⟨σ.symm, hg, eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hv))⟩

/-- The product of the six real local signs in the odd normalization. -/
theorem quarticArchimedeanSign :
    (∏ _ : {w : InfinitePlace M // w.IsReal}, Complex.I) = -1 := by
  classical
  rw [Finset.prod_const, Finset.card_univ]
  change Complex.I ^ nrRealPlaces M = -1
  rw [quarticBase_realPlaces, show (6 : ℕ) = 2*3 from rfl, pow_mul, Complex.I_sq]
  norm_num

end
end MO404462Q1

end

section

/-! The absolute different of the sextic base is a principal square.
Its square root is fixed by the normalizer of the cyclic quartic group. -/

namespace MO404462Q1

open Polynomial NumberField OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField nonZeroDivisors

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Irreducible (cubic : ℚ[X])) := ⟨cubic_irreducible⟩

namespace FiniteDifferentLocal
end FiniteDifferentLocal
open FiniteDifferentLocal

private abbrev FiniteDifferentLocal.K := AdjoinRoot definingPolynomial
private abbrev FiniteDifferentLocal.C := AdjoinRoot (cubic : ℚ[X])
private abbrev FiniteDifferentLocal.M := QuarticBase

private theorem cubic_rat_monic : (cubic : ℚ[X]).Monic := by
  unfold cubic
  monicity!

private theorem FiniteDifferentLocal.cubic_int_monic : (cubic : ℤ[X]).Monic := by
  unfold cubic
  monicity!

private theorem cubic_int_map : (cubic : ℤ[X]).map (Int.castRingHom ℚ) = cubic := by simp [cubic]

private def cubicIntegralRoot : 𝓞 C :=
  ⟨AdjoinRoot.root (cubic : ℚ[X]), integral_adjoinRoot cubic_int_monic cubic_int_map⟩

private def cubicDerivativeValue : 𝓞 C :=
  aeval cubicIntegralRoot (cubic : ℤ[X]).derivative

private def cubicDifferentGenerator : 𝓞 C :=
  cubicIntegralRoot ^ 2 + cubicIntegralRoot + 1

private theorem minpoly_cubicIntegralRoot : minpoly ℤ cubicIntegralRoot = (cubic : ℤ[X]) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [cubic_int_map]
  change (minpoly ℤ cubicIntegralRoot).map (algebraMap ℤ ℚ) = (cubic : ℚ[X])
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ C
    (IsIntegralClosure.isIntegral ℤ C cubicIntegralRoot)]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic cubic_rat_monic

private theorem cubicIntegralRoot_relation :
    cubicIntegralRoot ^ 3 - 11*cubicIntegralRoot ^ 2 - 14*cubicIntegralRoot - 1 = 0 := by
  have h := minpoly.aeval ℤ cubicIntegralRoot
  rw [minpoly_cubicIntegralRoot] at h
  simpa [cubic, map_ofNat] using h

private theorem norm_cubicDerivativeValue : Algebra.norm ℤ cubicDerivativeValue = -(163^2) := by
  apply (Int.cast_injective (α := ℚ))
  push_cast
  change algebraMap ℤ ℚ (Algebra.norm ℤ cubicDerivativeValue) = -(163:ℚ)^2
  rw [← Algebra.norm_localization ℤ ℤ⁰ (Rₘ := ℚ) (Sₘ := C) cubicDerivativeValue, cubicDerivativeValue,
    ← aeval_algebraMap_apply C, ← aeval_map_algebraMap ℚ,
    ← derivative_map, show Polynomial.map (algebraMap ℤ ℚ) (cubic : ℤ[X]) = cubic from cubic_int_map]
  let pb := AdjoinRoot.powerBasis cubic_rat_monic.ne_zero
  change Algebra.norm ℚ (aeval pb.gen (cubic : ℚ[X]).derivative) = _
  have hn := (resultant_eq_norm_aeval pb (cubic : ℚ[X]).derivative).symm
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic cubic_rat_monic] at hn
  refine hn.trans ?_
  have hd : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!
  have hpos : 0 < (cubic : ℚ[X]).degree := by
    rw [degree_eq_natDegree cubic_rat_monic.ne_zero, hd]
    decide
  rw [natDegree_derivative, resultant_deriv hpos, hd, cubic_rat_monic.leadingCoeff, mul_one,
    discr_cubicPolynomial]
  norm_num

set_option maxRecDepth 8192 in
private theorem cubic_different_eq_derivative :
    differentIdeal ℤ (𝓞 C) = Ideal.span {cubicDerivativeValue} := by
  let pb := AdjoinRoot.powerBasis cubic_rat_monic.ne_zero
  have hcond := conductor_mul_differentIdeal ℤ ℚ C cubicIntegralRoot pb.adjoin_gen_eq_top
  rw [minpoly_cubicIntegralRoot] at hcond
  change conductor ℤ cubicIntegralRoot * differentIdeal ℤ (𝓞 C) =
    Ideal.span {cubicDerivativeValue} at hcond
  have h := congrArg Ideal.absNorm hcond
  rw [map_mul, absNorm_differentIdeal C, cubic_discr_natAbs, Ideal.absNorm_span_singleton,
    norm_cubicDerivativeValue, Int.natAbs_neg, Int.natAbs_pow] at h
  have htop : conductor ℤ cubicIntegralRoot = ⊤ := by
    apply Ideal.absNorm_eq_one_iff.mp
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (163 : ℕ)^2)
      (h.trans (by rw [one_mul]; rfl))
  exact (Ideal.top_mul (differentIdeal ℤ (𝓞 C))).symm.trans
    ((congrArg (fun J : Ideal (𝓞 C) => J * differentIdeal ℤ (𝓞 C)) htop.symm).trans hcond)

private theorem cubic_different_eq_square :
    differentIdeal ℤ (𝓞 C) = Ideal.span {cubicDifferentGenerator} ^ 2 := by
  let a := cubicIntegralRoot
  have ha : a * (a^2-11*a-14) = 1 := by linear_combination cubicIntegralRoot_relation
  have hb : (a+1) * (-a^2+12*a+2) = 1 := by linear_combination -cubicIntegralRoot_relation
  have hu : IsUnit (a * (a+1)) := (IsUnit.of_mul_eq_one _ ha).mul (IsUnit.of_mul_eq_one _ hb)
  have hδ : cubicDerivativeValue * (a*(a+1)) = cubicDifferentGenerator ^ 2 := by
    have hd : cubicDerivativeValue = 3*a^2-22*a-14 := by
      simp [cubicDerivativeValue, cubic, derivative_sub, derivative_mul,
        derivative_X, derivative_ofNat, map_ofNat, a]
      ring
    rw [hd]
    unfold cubicDifferentGenerator
    change (3*a^2-22*a-14)*(a*(a+1)) = (a^2+a+1)^2
    linear_combination (2*a+1) * cubicIntegralRoot_relation
  rw [cubic_different_eq_derivative, Ideal.span_singleton_pow, ← hδ,
    ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr hu, Ideal.mul_top]

private def cubicEmbedding : C →ₐ[ℚ] M :=
  rootLift (cubic : ℚ[X]) _ cubic_root_in_quarticBase.choose_spec

local instance : Algebra C M := cubicEmbedding.toRingHom.toAlgebra

local instance : IsScalarTower ℚ C M :=
  IsScalarTower.of_algebraMap_eq (fun a => (cubicEmbedding.commutes a).symm)

private theorem cubic_in_quarticBase_relDegree : Module.finrank C M = 2 := by
  have hC : Module.finrank ℚ C = 3 :=
    finrank_quotient_span_eq_natDegree.trans (by unfold cubic; compute_degree!)
  have h := Module.finrank_mul_finrank ℚ C M
  rw [hC, quarticBase_degree] at h
  omega

private theorem cubic_in_quarticBase_unramified : differentIdeal (𝓞 C) (𝓞 M) = ⊤ := by
  have h := quarticBase_discr_natAbs
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow C (𝓞 C) M (𝓞 M),
    cubic_discr_natAbs, cubic_in_quarticBase_relDegree, ← pow_mul] at h
  apply Ideal.absNorm_eq_one_iff.mp
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < (163 : ℕ)^4) (h.trans (by simp))

/-- A generator for the square root of the absolute different of M. -/
def quarticDifferentSquareGenerator : 𝓞 M :=
  algebraMap (𝓞 C) (𝓞 M) cubicDifferentGenerator

theorem quarticDifferent_eq_principal_square :
    differentIdeal ℤ (𝓞 M) = Ideal.span {quarticDifferentSquareGenerator} ^ 2 := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 C) (𝓞 M),
    cubic_in_quarticBase_unramified, Ideal.top_mul, cubic_different_eq_square,
    Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  rfl

theorem quarticDifferentSquareGenerator_fixed :
    RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv quarticDifferentSquareGenerator =
      quarticDifferentSquareGenerator := by
  let x := cubicEmbedding (AdjoinRoot.root (cubic : ℚ[X]))
  have hx : aeval x (cubic : ℚ[X]) = 0 := by
    change aeval (cubicEmbedding (AdjoinRoot.root (cubic : ℚ[X]))) (cubic : ℚ[X]) = 0
    rw [aeval_algHom_apply cubicEmbedding]
    have hz : aeval (AdjoinRoot.root (cubic : ℚ[X]) : C) (cubic : ℚ[X]) = 0 :=
      aeval_adjoinRoot_of_dvd dvd_rfl
    rw [hz, map_zero]
  have hxK : aeval (algebraMap M K x) (cubic : ℚ[X]) = 0 := by
    rw [aeval_algebraMap_apply K, hx, map_zero]
  have hf : quarticBaseNormalizer x = x := by
    apply (algebraMap M K).injective
    change quarticNormalizer (x : K) = (x : K)
    exact cubicRoot_fixed_of_pow_four quarticNormalizer quarticNormalizer_pow_four hxK
  have hy : (quarticDifferentSquareGenerator : M) = x^2+x+1 := by
    let y := AdjoinRoot.root (cubic : ℚ[X])
    change cubicEmbedding (y^2+y+1) = x^2+x+1
    simp only [map_add, map_pow, map_one, x, y]
  apply RingOfIntegers.ext
  rw [RingOfIntegers.mapRingEquiv_apply, hy]
  change quarticBaseNormalizer (x^2+x+1) = x^2+x+1
  simp only [map_add, map_pow, map_one, hf]



open IsDedekindDomain

private def normalizerIntegers : (𝓞 M) ≃+* (𝓞 M) :=
  RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv

private def normalizerIdeals : Ideal (𝓞 M) ≃* Ideal (𝓞 M) where
  toFun I := I.map normalizerIntegers.toRingHom
  invFun I := I.map normalizerIntegers.symm.toRingHom
  left_inv I := by
    change Ideal.map normalizerIntegers.symm.toRingHom (Ideal.map normalizerIntegers.toRingHom I) = I
    rw [Ideal.map_map]
    have h : normalizerIntegers.symm.toRingHom.comp normalizerIntegers.toRingHom = RingHom.id _ := by
      ext1 x
      exact normalizerIntegers.symm_apply_apply x
    rw [h, Ideal.map_id]
  right_inv I := by
    change Ideal.map normalizerIntegers.toRingHom (Ideal.map normalizerIntegers.symm.toRingHom I) = I
    rw [Ideal.map_map]
    have h : normalizerIntegers.toRingHom.comp normalizerIntegers.symm.toRingHom = RingHom.id _ := by
      ext1 x
      exact normalizerIntegers.apply_symm_apply x
    rw [h, Ideal.map_id]
  map_mul' I J := Ideal.map_mul _ I J

private abbrev squareRootDifferentM : Ideal (𝓞 M) := Ideal.span {quarticDifferentSquareGenerator}

private theorem squareRootDifferentM_fixed :
    normalizerIdeals squareRootDifferentM = squareRootDifferentM := by
  change (Ideal.span {quarticDifferentSquareGenerator}).map normalizerIntegers.toRingHom = _
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x : 𝓞 M => Ideal.span {x}) quarticDifferentSquareGenerator_fixed

private theorem prime_multiplicity_fixed
    (v : HeightOneSpectrum (𝓞 M)) :
    _root_.multiplicity (quarticPrimePermutation v).asIdeal squareRootDifferentM =
      _root_.multiplicity v.asIdeal squareRootDifferentM := by
  have hv : normalizerIdeals v.asIdeal = (quarticPrimePermutation v).asIdeal :=
    (Ideal.comap_symm normalizerIntegers).symm
  calc
    _ = _root_.multiplicity (normalizerIdeals v.asIdeal) (normalizerIdeals squareRootDifferentM) := by
      rw [hv, squareRootDifferentM_fixed]
    _ = _ := multiplicity_map_eq normalizerIdeals

private def quarticPrimeCharacterUnit (v : HeightOneSpectrum (𝓞 M)) : ℂˣ :=
  quarticGaloisCharacter (quarticFrobenius v)

private theorem quarticPrimeCharacterUnit_inversion (v : HeightOneSpectrum (𝓞 M)) :
    quarticPrimeCharacterUnit (quarticPrimePermutation v) = (quarticPrimeCharacterUnit v)⁻¹ := by
  apply Units.ext
  simpa only [quarticPrimeCharacterUnit, quarticArtinPrimeValue, Units.val_inv_eq_inv_val] using quarticArtinPrimeValue_inversion v

/-- The product of the quartic Frobenius values on an integral ideal,
counted with multiplicity. -/
def quarticIdealArtinValue (I : Ideal (𝓞 M)) : ℂˣ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 M), quarticPrimeCharacterUnit v ^
    (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal

theorem quarticFactorCount (v : HeightOneSpectrum (𝓞 M)) {I : Ideal (𝓞 M)} (hI : I ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal = _root_.multiplicity v.asIdeal I := by
  have he := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI
  rw [normalize_eq v.asIdeal] at he
  exact Nat.cast_injective (R := ℕ∞)
    (he.symm.trans (finiteMultiplicity_of_emultiplicity_eq_natCast he).emultiplicity_eq_multiplicity)

theorem quarticFractionalCount (v : HeightOneSpectrum (𝓞 M)) {I : Ideal (𝓞 M)} (hI : I ≠ 0) :
    FractionalIdeal.count M v (I : FractionalIdeal (𝓞 M)⁰ M) = (_root_.multiplicity v.asIdeal I : ℤ) := by
  rw [FractionalIdeal.count_well_defined M (J := I) (a := 1), Ideal.span_singleton_one,
    ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one,
    Associates.count_zero v.associates_irreducible, Nat.cast_zero, sub_zero,
    Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot, quarticFactorCount v hI]
  · simpa only [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  · simp

theorem quarticIdealArtinValue_of_ne_zero {I : Ideal (𝓞 M)} (hI : I ≠ 0) :
    quarticIdealArtinValue I = ∏ᶠ v : HeightOneSpectrum (𝓞 M),
      quarticGaloisCharacter (quarticFrobenius v) ^ _root_.multiplicity v.asIdeal I := by
  apply finprod_congr
  intro v
  let : v.asIdeal.IsPrime := v.isPrime
  change _ ^ (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal = _ ^ _
  congr 1
  exact quarticFactorCount v hI

theorem quarticIdealArtinValue_pow (I : Ideal (𝓞 M)) (n : ℕ) :
    quarticIdealArtinValue (I^n) = quarticIdealArtinValue I ^ n := by
  unfold quarticIdealArtinValue
  have h : Function.HasFiniteSupport (fun v : HeightOneSpectrum (𝓞 M) =>
      (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal) :=
    (UniqueFactorizationMonoid.normalizedFactors I).hasFiniteSupport_count.comp_of_injective
      HeightOneSpectrum.asIdeal_injective
  rw [finprod_pow (h.hasFiniteMulSupport_fun_pow quarticPrimeCharacterUnit)]
  apply finprod_congr
  intro v
  rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul, mul_comm n, pow_mul]

private theorem squareRootDifferentM_artin_inv :
    quarticIdealArtinValue squareRootDifferentM =
      (quarticIdealArtinValue squareRootDifferentM)⁻¹ := by
  have hne : squareRootDifferentM ≠ 0 := by
    intro h
    have hd := quarticDifferent_eq_principal_square
    change differentIdeal ℤ (𝓞 M) = squareRootDifferentM ^ 2 at hd
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hd
    exact differentIdeal_ne_bot hd
  rw [quarticIdealArtinValue_of_ne_zero hne]
  rw [← finprod_inv_distrib]
  conv_lhs => rw [← finprod_comp_equiv quarticPrimePermutation]
  apply finprod_congr
  intro v
  change quarticPrimeCharacterUnit (quarticPrimePermutation v) ^ _ = (quarticPrimeCharacterUnit v ^ _)⁻¹
  rw [prime_multiplicity_fixed, quarticPrimeCharacterUnit_inversion, inv_pow]

/-- The absolute different evaluates to one under the concrete quartic
Artin character. This is the finite product in the unramified Tate formula. -/
theorem quarticDifferent_artinValue :
    quarticIdealArtinValue (differentIdeal ℤ (𝓞 M)) = 1 := by
  rw [quarticDifferent_eq_principal_square, quarticIdealArtinValue_pow, pow_two]
  calc
    _ = quarticIdealArtinValue squareRootDifferentM *
        (quarticIdealArtinValue squareRootDifferentM)⁻¹ := congrArg
          (fun z => quarticIdealArtinValue squareRootDifferentM * z) squareRootDifferentM_artin_inv
    _ = 1 := mul_inv_cancel _

/-- The same finite root product in the integer exponent normalization of
the local additive character levels. -/
theorem quarticDifferent_localPowerProduct :
    (∏ᶠ v : HeightOneSpectrum (𝓞 M), quarticArtinPrimeValue v ^
      FractionalIdeal.count M v (differentIdeal ℤ (𝓞 M))) = 1 := by
  let D := differentIdeal ℤ (𝓞 M)
  have hD : D ≠ 0 := differentIdeal_ne_bot
  calc
    _ = (quarticIdealArtinValue D : ℂ) := by
      rw [quarticIdealArtinValue_of_ne_zero hD]
      change _ = (Units.coeHom ℂ) (∏ᶠ v : HeightOneSpectrum (𝓞 M),
        quarticPrimeCharacterUnit v ^ _root_.multiplicity v.asIdeal D)
      rw [(Units.coeHom ℂ).map_finprod_of_injective Units.val_injective]
      apply finprod_congr
      intro v
      let : v.asIdeal.IsPrime := v.isPrime
      rw [quarticFractionalCount v hD, zpow_natCast]
      exact ((Units.coeHom ℂ).map_pow (quarticPrimeCharacterUnit v) _).symm
    _ = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) quarticDifferent_artinValue

end
end MO404462Q1

end

section

/-
Adapted from Mathlib/NumberTheory/NumberField/AdeleRing.lean (9a422c5).
Copyright (c) 2024 Salvatore Mercuri, María Inés de Frutos-Fernández.
Released under Apache 2.0. See ../fermats-last-theorem/LICENSE.
-/

/-! Compatibility with the idèle notation used by Mathlib at 9a422c5.
The maps are the same one-place inclusions and diagonal principal map.
The adelic norm on units is the product of the local absolute values. -/

noncomputable section
open IsDedekindDomain
open scoped NumberField Classical

namespace NumberField

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

abbrev IdeleGroup := (AdeleRing R K)ˣ

namespace IdeleGroup

def unitEmbedding : Kˣ →* IdeleGroup R K :=
  Units.map (algebraMap K (AdeleRing R K)).toMonoidHom

def ofCompletion (w : InfinitePlace K) : w.Completionˣ →* IdeleGroup R K :=
  Units.map ((MonoidHom.mulSingle InfinitePlace.Completion w).prod (1 : w.Completion →* FiniteAdeleRing R K))

def ofAdicCompletion (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ →* IdeleGroup R K :=
  let A := fun w : HeightOneSpectrum R => w.adicCompletionIntegers K
  let m : v.adicCompletion K →* FiniteAdeleRing R K :=
    ⟨⟨RestrictedProduct.mulSingle A v, RestrictedProduct.mulSingle_one A v⟩,
      RestrictedProduct.mulSingle_mul A v⟩
  Units.map ((1 : v.adicCompletion K →* InfiniteAdeleRing K).prod m)

abbrev principalSubgroup : Subgroup (IdeleGroup R K) := (unitEmbedding R K).range

end IdeleGroup

abbrev IdeleClassGroup := IdeleGroup R K ⧸ IdeleGroup.principalSubgroup R K

namespace AdeleRing

variable {R K}
theorem isUnit_iff {x : AdeleRing R K} : IsUnit x ↔ (∀ v, x.1 v ≠ 0) ∧ (∀ v, x.2 v ≠ 0) ∧
    ∀ᶠ v in Filter.cofinite, Valued.v (x.2 v) = 1 := by
  obtain ⟨a, b⟩ := x
  have ha : IsUnit a ↔ ∀ v, a v ≠ 0 :=
    (Pi.isUnit_iff (x := (show (v : InfinitePlace K) → v.Completion from a))).trans
      (forall_congr' fun _ => isUnit_iff_ne_zero)
  exact (Prod.isUnit_iff (x := (a,b))).trans
    (and_congr ha (FiniteAdeleRing.isUnit_iff (a := b)))

variable [NumberField K] [Module.Finite ℤ R] [Module.Free ℤ R]

instance : Norm (AdeleRing R K) where
  norm x := if IsUnit x then (∏ w, ‖x.1 w‖ ^ w.mult) * ∏ᶠ v, ‖x.2 v‖ else 0

theorem norm_apply_of_isUnit {x : AdeleRing R K} (hx : IsUnit x) :
    ‖x‖ = (∏ w, ‖x.1 w‖ ^ w.mult) * ∏ᶠ v, ‖x.2 v‖ := if_pos hx

end AdeleRing
end NumberField
end

end

section

/-! The product of the unramified Frobenius characters and six real sign
characters on the idèles of the sextic field. -/

namespace MO404462Q1

open NumberField IsDedekindDomain OMA.S_mo_404462
open scoped NumberField Classical Topology NNReal

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
namespace QuarticIdeleLocal
end QuarticIdeleLocal
open QuarticIdeleLocal

private abbrev QuarticIdeleLocal.M := QuarticBase
private abbrev A := AdeleRing (𝓞 M) M
private abbrev V := HeightOneSpectrum (𝓞 M)
private abbrev I := IdeleGroup (𝓞 M) M

private def finiteTerm (x : I) (v : V) : ℂˣ :=
  quarticGaloisCharacter (quarticFrobenius v) ^
    (-WithZero.log (Valued.v ((x : A).2 v)))

private theorem finiteTerm_support (x : I) : Function.HasFiniteMulSupport (finiteTerm x) := by
  apply (Filter.eventually_cofinite.mp ((AdeleRing.isUnit_iff.mp x.isUnit).2.2)).subset
  intro v hv h
  exact hv (by simp [finiteTerm, h])

private def finiteCharacter : I →* ℂˣ where
  toFun x := ∏ᶠ v, finiteTerm x v
  map_one' := finprod_eq_one_of_forall_eq_one fun v => by
    change _ ^ (-WithZero.log (Valued.v (1 : v.adicCompletion M))) = _
    simp
  map_mul' x y := by
    rw [← finprod_mul_distrib (finiteTerm_support x) (finiteTerm_support y)]
    apply finprod_congr
    intro v
    have hx := (AdeleRing.isUnit_iff.mp x.isUnit).2.1 v
    have hy := (AdeleRing.isUnit_iff.mp y.isUnit).2.1 v
    change _ ^ (-WithZero.log (Valued.v (((x : A).2 v) * ((y : A).2 v)))) = _
    rw [map_mul, WithZero.log_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy),
      neg_add, zpow_add]
    rfl

private def realSign : ℝˣ →* ℂˣ where
  toFun x := if 0 < (x : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul]
    rcases lt_or_gt_of_ne x.ne_zero with hx | hx <;>
      rcases lt_or_gt_of_ne y.ne_zero with hy | hy <;>
      simp [hx, hy, hx.le, hy.le, mul_pos_of_neg_of_neg,
        mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
        not_lt_of_ge]

private def realComponent (w : InfinitePlace M) : I →* ℝˣ :=
  Units.map (((InfinitePlace.Completion.ringEquivRealOfIsReal
    (quarticBase_isTotallyReal.isReal w)).toRingHom.comp
    ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))).toMonoidHom)

private def infiniteCharacter : I →* ℂˣ :=
  ∏ w : InfinitePlace M, realSign.comp (realComponent w)

/-- The character on the full idèle group with the prescribed finite and infinite components. -/
def quarticIdeleCharacter : IdeleGroup (𝓞 QuarticBase) QuarticBase →* ℂˣ :=
  finiteCharacter * infiniteCharacter

private theorem idele_formula (x : I) : quarticIdeleCharacter x =
    (∏ᶠ v, finiteTerm x v) * ∏ w, realSign (realComponent w x) := by
  simp [quarticIdeleCharacter, finiteCharacter, infiniteCharacter]

theorem quarticIdeleCharacter_finite (v : V) (u : (v.adicCompletion M)ˣ) :
    quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) =
      quarticGaloisCharacter (quarticFrobenius v) ^
        (-WithZero.log (Valued.v (u : v.adicCompletion M))) := by
  let x := IdeleGroup.ofAdicCompletion (𝓞 M) M v u
  have ha (w : InfinitePlace M) : realComponent w x = 1 := by
    apply Units.ext
    exact map_one (InfinitePlace.Completion.ringEquivRealOfIsReal
      (quarticBase_isTotallyReal.isReal w))
  change quarticIdeleCharacter x = _
  rw [idele_formula, finprod_eq_single _ v]
  · simp only [ha, map_one, Finset.prod_const_one, mul_one]
    unfold finiteTerm
    change _ ^ (-WithZero.log (Valued.v (Pi.mulSingle v (u : v.adicCompletion M) v))) = _
    rw [Pi.mulSingle_eq_same]
  · intro p hp
    change _ ^ (-WithZero.log (Valued.v (Pi.mulSingle v (u : v.adicCompletion M) p))) = _
    simp [Pi.mulSingle_eq_of_ne hp]

theorem quarticIdeleCharacter_unramified (v : V) (u : (v.adicCompletion M)ˣ)
    (hu : Valued.v (u : v.adicCompletion M) = 1) :
    quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) = 1 := by
  simp [quarticIdeleCharacter_finite, hu]

theorem quarticIdeleCharacter_uniformizer (v : V) (u : (v.adicCompletion M)ˣ)
    (hu : Valued.v (u : v.adicCompletion M) = WithZero.exp (-1 : ℤ)) :
    (quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) : ℂ) =
      quarticArtinPrimeValue v := by
  simp [quarticIdeleCharacter_finite, hu, quarticArtinPrimeValue]

theorem quarticIdeleCharacter_real (w : InfinitePlace M) (u : w.Completionˣ) :
    quarticIdeleCharacter (IdeleGroup.ofCompletion (𝓞 M) M w u) =
      if 0 < InfinitePlace.Completion.ringEquivRealOfIsReal
        (quarticBase_isTotallyReal.isReal w) (u : w.Completion) then 1 else -1 := by
  let x := IdeleGroup.ofCompletion (𝓞 M) M w u
  have hf (v : V) : finiteTerm x v = 1 := by
    change _ ^ (-WithZero.log (Valued.v (1 : v.adicCompletion M))) = _
    simp
  change quarticIdeleCharacter x = _
  rw [idele_formula, finprod_eq_one_of_forall_eq_one hf, one_mul, Finset.prod_eq_single w]
  · change (if 0 < InfinitePlace.Completion.ringEquivRealOfIsReal
        (quarticBase_isTotallyReal.isReal w) (Pi.mulSingle w (u : w.Completion) w)
      then _ else _) = _
    rw [Pi.mulSingle_eq_same]
  · intro v _ hv
    have h : realComponent v x = 1 := by
      apply Units.ext
      change InfinitePlace.Completion.ringEquivRealOfIsReal _
        (Pi.mulSingle w (u : w.Completion) v) = 1
      rw [Pi.mulSingle_eq_of_ne hv, map_one]
    rw [h, map_one]
  · simp

theorem quarticIdeleCharacter_pow_four (x : I) : quarticIdeleCharacter x ^ 4 = 1 := by
  rw [idele_formula, mul_pow, finprod_pow (finiteTerm_support x), ← Finset.prod_pow]
  have hf (v : V) : finiteTerm x v ^ 4 = 1 := by
    have h : quarticGaloisCharacter (quarticFrobenius v) ^ 4 = 1 :=
      Units.ext (quarticArtinPrimeValue_pow_four v)
    unfold finiteTerm
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]
  have ha (w : InfinitePlace M) : realSign (realComponent w x) ^ 4 = 1 := by
    change (if _ then _ else _) ^ 4 = _
    split
    · exact one_pow 4
    · apply Units.ext
      change (-1 : ℂ) ^ 4 = 1
      norm_num
  rw [finprod_eq_one_of_forall_eq_one hf, Finset.prod_eq_one (fun w _ => ha w), one_mul]

theorem quarticIdeleCharacter_unitary (x : I) : ‖(quarticIdeleCharacter x : ℂ)‖ = 1 := by
  have h := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (quarticIdeleCharacter_pow_four x)
  simp only [Units.val_pow_eq_pow_val, Units.val_one, norm_one, norm_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 4 ≠ 0)).mp h

private theorem all_integral_nhds :
    ∀ᶠ x : I in 𝓝 1, ∀ v : V, (x : A).2 v ∈ v.adicCompletionIntegers M := by
  have ho : IsOpen {f : FiniteAdeleRing (𝓞 M) M | ∀ v, f v ∈ v.adicCompletionIntegers M} :=
    RestrictedProduct.isOpen_forall_mem (fun v : V => Valued.isOpen_valuationSubring
      (v.adicCompletion M))
  have hc : Continuous (fun x : I => (x : A).2) := continuous_snd.comp Units.continuous_val
  exact (ho.preimage hc).mem_nhds (fun v => (v.adicCompletionIntegers M).one_mem)

private theorem finiteCharacter_continuous : Continuous finiteCharacter := by
  apply continuous_of_tendsto_nhds_one finiteCharacter
  apply tendsto_const_nhds.congr'
  have hi : ∀ᶠ x : I in 𝓝 1, ∀ v : V, (x⁻¹ : I).val.2 v ∈ v.adicCompletionIntegers M :=
    (continuous_inv.tendsto (1 : I)).eventually (by simpa using all_integral_nhds)
  filter_upwards [all_integral_nhds, hi] with x hx hy
  symm
  apply finprod_eq_one_of_forall_eq_one
  intro v
  have hmul : (x : A).2 v * (x⁻¹ : I).val.2 v = 1 :=
    congrArg (fun z : A => z.2 v) x.val_inv
  have hle : Valued.v ((x : A).2 v) ≤ 1 := hx v
  have hi' : Valued.v ((x⁻¹ : I).val.2 v) ≤ 1 := hy v
  have h : Valued.v ((x : A).2 v) = 1 := by
    apply le_antisymm hle
    calc
      1 = Valued.v ((x : A).2 v) * Valued.v ((x⁻¹ : I).val.2 v) := by
        rw [← map_mul, hmul, map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le hi'
  simp [finiteTerm, h]

theorem quarticIdeleCharacter_continuous : Continuous quarticIdeleCharacter := by
  have hr (w : InfinitePlace M) : Continuous (realSign.comp (realComponent w)) := by
    apply continuous_of_tendsto_nhds_one
    apply tendsto_const_nhds.congr'
    have hc : Continuous (fun x : I => (realComponent w x : ℝ)) :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal
        (quarticBase_isTotallyReal.isReal w)).continuous.comp
          ((continuous_apply w).comp (continuous_fst.comp Units.continuous_val))
    filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage hc).mem_nhds
      (show 0 < (realComponent w (1 : I) : ℝ) by simp)] with x hx
    change (1 : ℂˣ) = (if 0 < (realComponent w x : ℝ) then _ else _)
    change 0 < (realComponent w x : ℝ) at hx
    split
    · rfl
    · rename_i h
      exact (h hx).elim
  change Continuous (fun x : I => finiteCharacter x * infiniteCharacter x)
  apply finiteCharacter_continuous.mul
  have heq : (fun x => infiniteCharacter x) = fun x => ∏ w, realSign (realComponent w x) := by
    funext x
    simp [infiniteCharacter]
  change Continuous (fun x => infiniteCharacter x)
  rw [heq]
  exact continuous_finsetProd Finset.univ (fun w _ => hr w)

/-- A negative unit at one real place is a norm-one idèle on which the
quartic character is nontrivial. -/
theorem exists_norm_one_quarticIdeleCharacter_ne_one :
    ∃ x : I, ‖(x : A)‖ = 1 ∧ quarticIdeleCharacter x ≠ 1 := by
  let w : InfinitePlace M := Classical.choice inferInstance
  let x := IdeleGroup.ofCompletion (𝓞 M) M w (-1)
  refine ⟨x, ?_, ?_⟩
  · rw [AdeleRing.norm_apply_of_isUnit x.isUnit]
    have ha (v : InfinitePlace M) : ‖(x : A).1 v‖ ^ v.mult = 1 := by
      change ‖Pi.mulSingle w (-1 : w.Completion) v‖ ^ v.mult = 1
      by_cases h : v = w
      · subst v
        simp
      · simp [Pi.mulSingle_eq_of_ne h]
    have hf (v : V) : ‖(x : A).2 v‖ = 1 := norm_one
    rw [Finset.prod_eq_one (fun v _ => ha v), finprod_eq_one_of_forall_eq_one hf, one_mul]
  · apply_fun (fun u : ℂˣ => (u : ℂ))
    simp [x, quarticIdeleCharacter_real]

private theorem principalRealProduct (z : Mˣ) :
    (∏ w : InfinitePlace M, (realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z) : ℝ)) =
      (Algebra.norm ℚ (z : M) : ℝ) := by
  let : IsTotallyReal M := quarticBase_isTotallyReal
  let e : (M →+* ℂ) ≃ InfinitePlace M :=
    ⟨InfinitePlace.mk, InfinitePlace.embedding,
      fun f => InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal f),
      InfinitePlace.mk_embedding⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, Complex.ofReal_ratCast]
  change _ = algebraMap ℚ ℂ (Algebra.norm ℚ (z : M))
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom M ℂ) (fun f => f (z : M))
    (fun f => f (z : M)) (fun _ => rfl)]
  apply Fintype.prod_equiv e.symm
  intro w
  change ((InfinitePlace.Completion.extensionEmbeddingOfIsReal _
    (((WithAbs.equiv w.val).symm (z : M) : WithAbs w.val) : w.Completion)) : ℂ) = _
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply,
    InfinitePlace.embedding_of_isReal_apply]
  rfl

theorem quarticBase_prod_signs (z : Mˣ) :
    (∏ w : InfinitePlace M, ((SignType.sign
      (InfinitePlace.embedding_of_isReal (quarticBase_isTotallyReal.isReal w) (z : M)) : ℤ) : ℂ)) =
      if 0 < Algebra.norm ℚ (z : M) then 1 else -1 := by
  let f := fun w : InfinitePlace M => realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z)
  have he (w : InfinitePlace M) : (f w : ℝ) =
      InfinitePlace.embedding_of_isReal (quarticBase_isTotallyReal.isReal w) (z : M) :=
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe _
      ((WithAbs.equiv w.val).symm (z : M))
  calc
    _ = ∏ w, ((realSign (f w) : ℂˣ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro w _
      rw [← he]
      rcases lt_or_gt_of_ne (f w).ne_zero with h | h
      · simp [realSign, h.not_gt, sign_neg h]
      · simp [realSign, h, sign_pos h]
    _ = (↑(realSign (∏ w, f w)) : ℂ) := by rw [map_prod, Units.coe_prod]
    _ = _ := by
      change (↑(if 0 < ((∏ w, f w : ℝˣ) : ℝ) then (1 : ℂˣ) else -1) : ℂ) = _
      rw [Units.coe_prod, show (∏ w, (f w : ℝ)) = _ from principalRealProduct z]
      split <;> rename_i h <;> norm_cast at h ⊢ <;> simp [h]

theorem quarticIdeleCharacter_integral (a : 𝓞 M) (ha : a ≠ 0) :
    let z := Units.mk0 (a : M) (by exact_mod_cast ha)
    quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M z) =
      quarticIdealArtinValue (Ideal.span {a}) *
        (if 0 < Algebra.norm ℚ (a : M) then 1 else -1) := by
  intro z
  rw [idele_formula, ← map_prod]
  congr 1
  · rw [quarticIdealArtinValue_of_ne_zero (show Ideal.span {a} ≠ 0 by simpa using ha)]
    apply finprod_congr
    intro v
    change _ ^ (-WithZero.log (Valued.v (((a : M) : v.adicCompletion M)))) = _
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v ha, WithZero.log_exp, neg_neg,
      zpow_natCast]
  · change (if 0 < ((∏ w, realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z)) : ℝˣ).val
      then _ else _) = _
    have hp : (↑(∏ w, realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z)) : ℝ) =
        ∏ w, (realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z) : ℝ) :=
      map_prod (Units.coeHom ℝ) _ _
    rw [hp, principalRealProduct]
    norm_cast

/-- Descent to the idèle class group is equivalent to the explicit
reciprocity law on principal integral ideals. -/
theorem quarticIdeleCharacter_principal_iff :
    IdeleGroup.principalSubgroup (𝓞 M) M ≤ quarticIdeleCharacter.ker ↔
      ∀ a : 𝓞 M, a ≠ 0 → quarticIdealArtinValue (Ideal.span {a}) =
        if 0 < Algebra.norm ℚ (a : M) then 1 else -1 := by
  constructor
  · intro h a ha
    let z := Units.mk0 (a : M) (by exact_mod_cast ha)
    have hz : quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M z) = 1 :=
      h ⟨z, rfl⟩
    rw [quarticIdeleCharacter_integral a ha] at hz
    by_cases hp : 0 < Algebra.norm ℚ (a : M)
    · simpa [hp] using hz
    · simp [hp] at hz ⊢
      simpa using congrArg Neg.neg hz
  · intro h x hx
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 M) (z : M)
    have ha : a ≠ 0 := by
      rintro rfl
      exact z.ne_zero (by simpa using hab.symm)
    have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
    let unitOf (c : 𝓞 M) (hc : c ≠ 0) := Units.mk0 (c : M) (by exact_mod_cast hc)
    have hunit (c : 𝓞 M) (hc : c ≠ 0) :
        quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M (unitOf c hc)) = 1 := by
      rw [quarticIdeleCharacter_integral c hc, h c hc]
      split <;> simp
    have hz : z = unitOf a ha / unitOf b hb' := Units.ext hab.symm
    change quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M z) = 1
    rw [hz, map_div, map_div, hunit a ha, hunit b hb', div_one]

theorem exists_quarticIdeleClassCharacter_of_principal
    (h : ∀ a : 𝓞 M, a ≠ 0 → quarticIdealArtinValue (Ideal.span {a}) =
      if 0 < Algebra.norm ℚ (a : M) then 1 else -1) :
    ∃ χ : IdeleClassGroup (𝓞 M) M →* ℂˣ, Continuous χ ∧
      χ.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 M) M)) =
        quarticIdeleCharacter := by
  let N := IdeleGroup.principalSubgroup (𝓞 M) M
  let χ := QuotientGroup.lift N quarticIdeleCharacter (quarticIdeleCharacter_principal_iff.mpr h)
  refine ⟨χ, ?_, rfl⟩
  exact (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr quarticIdeleCharacter_continuous

/-- At a real place the archimedean parameter in the Tate convention is
`(u,a) = (0,1)`. -/
theorem quartic_real_tate_parameter (w : InfinitePlace M) (u : w.Completionˣ) :
    (quarticIdeleCharacter (IdeleGroup.ofCompletion (𝓞 M) M w u) : ℂ) =
      (‖(u : w.Completion)‖ : ℂ) ^ ((w.mult : ℂ) * 0) *
      (InfinitePlace.Completion.extensionEmbedding w (u : w.Completion) /
        (‖(u : w.Completion)‖ : ℂ)) ^ (1 : ℤ) := by
  let r := InfinitePlace.Completion.extensionEmbeddingOfIsReal
    (quarticBase_isTotallyReal.isReal w)
  have hn : |r (u : w.Completion)| = ‖(u : w.Completion)‖ := by
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      (quarticBase_isTotallyReal.isReal w)).norm_map_of_map_zero (map_zero r) _
  have hr : r (u : w.Completion) ≠ 0 := (_root_.map_ne_zero r).mpr u.ne_zero
  rw [quarticIdeleCharacter_real, mul_zero, Complex.cpow_zero, one_mul, zpow_one,
    ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (quarticBase_isTotallyReal.isReal w)]
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply, ← hn]
  rcases lt_or_gt_of_ne hr with h | h
  · split
    · rename_i hp
      exact (not_lt.mpr h.le hp).elim
    · rw [abs_of_neg h, Complex.ofReal_neg]
      field_simp [hr]
      exact neg_one_mul _
  · split
    · rw [abs_of_pos h, div_self (Complex.ofReal_ne_zero.mpr hr)]
      rfl
    · rename_i hp
      exact (hp h).elim

/-- The negative idèle at one real place has order two. In particular it
lies in the kernel of the positive Haar modulus used by the global theorem. -/
theorem quartic_nontrivial_on_positive_modulus_kernel (δ : I →* ℝ≥0) :
    ∃ x ∈ δ.ker, quarticIdeleCharacter x ≠ 1 := by
  let w : InfinitePlace M := Classical.choice inferInstance
  let e := IdeleGroup.ofCompletion (𝓞 M) M w
  let x := e (-1)
  have hx : x ^ 2 = 1 := by
    change (e (-1)) ^ 2 = 1
    rw [← map_pow, neg_one_sq, map_one]
  have hd : δ x ^ 2 = 1 := by rw [← map_pow, hx, map_one]
  refine ⟨x, ?_, ?_⟩
  · exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hd
  · apply_fun (fun z : ℂˣ => (z : ℂ))
    simp [x, e, quarticIdeleCharacter_real]

/-- Tate's unramified condition is tested on an element and its inverse
in the valuation ring. -/
theorem quartic_tate_unramified (v : V) (u : (v.adicCompletion M)ˣ)
    (h : (u : v.adicCompletion M) ∈ v.adicCompletionIntegers M)
    (hi : ((u⁻¹ : (v.adicCompletion M)ˣ) : v.adicCompletion M) ∈ v.adicCompletionIntegers M) :
    quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) = 1 := by
  apply quarticIdeleCharacter_unramified
  apply le_antisymm h
  calc
    1 = Valued.v (u : v.adicCompletion M) * Valued.v ((u⁻¹ : (v.adicCompletion M)ˣ) : v.adicCompletion M) := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right zero_le hi

end
end MO404462Q1

end
