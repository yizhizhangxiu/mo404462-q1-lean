import MO404462IdealSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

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
