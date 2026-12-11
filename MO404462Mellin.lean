import MO404462Completion
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-! Assemble the genuine zeta continuation from a theta functional equation
and its Mellin identification on the convergent half-plane. -/

namespace MO404462Q1

noncomputable section

/-- The corrected entire Mellin transform for a pair of weight one and
functional equation constant one. -/
def thetaCompletion (P : WeakFEPair ℂ) (s : ℂ) : ℂ :=
  s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀

theorem thetaCompletion_differentiable (P : WeakFEPair ℂ) :
    Differentiable ℂ (thetaCompletion P) := by
  have h := P.differentiable_Λ₀
  unfold thetaCompletion
  fun_prop

theorem thetaCompletion_eq (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1)
    {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    thetaCompletion P s = s * (s - 1) * P.Λ s := by
  rw [thetaCompletion, WeakFEPair.Λ, hk, hε, Complex.ofReal_one, smul_eq_mul, smul_eq_mul]
  have hn₁ : 1 - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

theorem thetaCompletion_reflect (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1)
    (hself : P.symm = P) (s : ℂ) : thetaCompletion P (1 - s) = thetaCompletion P s := by
  have hΛ := P.functional_equation₀ s
  rw [hk, Complex.ofReal_one, hε, one_smul, hself] at hΛ
  have hfg : P.g₀ = P.f₀ := congrArg WeakFEPair.f₀ hself
  rw [thetaCompletion, thetaCompletion, hΛ, hfg]
  ring

open NumberField in
/-- The unwinding step from a Mellin transform of the true ideal series.
The theta input is stated by the ordinary Mellin equation on Re(s) > 1. -/
theorem thetaCompletion_agrees {K : Type*} [Field K] [NumberField K]
    (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1)
    (hM : ∀ s : ℂ, 1 < s.re →
      mellin (P.f · - P.f₀) s = gammaFactor K s * dedekindZeta K s)
    (s : ℂ) (hs : 1 < s.re) :
    thetaCompletion P s = s * (s - 1) * gammaFactor K s * dedekindZeta K s := by
  have h₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h₁ : s ≠ 1 := by rintro rfl; norm_num at hs
  have h := (P.hasMellin (show P.k < s.re by rwa [hk])).2
  rw [thetaCompletion_eq P hk hε h₀ h₁, ← h, hM s hs]
  ring

open NumberField in
theorem isContinuation_of_thetaMellin {K : Type*} [Field K] [NumberField K]
    (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1)
    (hM : ∀ s : ℂ, 1 < s.re →
      mellin (P.f · - P.f₀) s = gammaFactor K s * dedekindZeta K s) :
    OMA.S_mo_404462.IsDedekindZetaContinuation K
      (zetaOfCompletion K (thetaCompletion P)) :=
  isContinuation_zetaOfCompletion K (thetaCompletion_differentiable P)
    (thetaCompletion_agrees P hk hε hM)

end
end MO404462Q1
