import MO404462Completion
import MO404462Jet
import Mathlib.Analysis.Calculus.LogDeriv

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
