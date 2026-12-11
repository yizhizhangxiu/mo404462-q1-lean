import MO404462Jet
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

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
