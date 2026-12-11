import MO404462Jet
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ZetaValues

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
