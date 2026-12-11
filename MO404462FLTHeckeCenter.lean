import MO404462FLTQuarticRoot

namespace MO404462Q1

open NumberField OMA.S_mo_404462 LanglandsTunnell LanglandsTunnell.Converse
open scoped NumberField Classical Topology

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase

/-- Inversion of the quartic character permutes the primes of the sextic
base and preserves their norms. The two entire Tate completions are therefore
the same function. The negative global sign forces a zero at the center. -/
theorem quartic_completed_zero_of_pinned_native {N : ℝ}
    (h : IsNicePinned (quarticHeckeDatumNative quarticIdeleCharacter)
      (fun _ => 1) (fun _ => 1) (-1) N) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      (∀ s : ℂ, 1 < s.re →
        Λ s = Complex.Gammaℝ (s + 1)^6 * quarticEuler quarticArtinPrimeValue s) ∧
      (∀ s : ℂ, Λ s = -((N : ℂ) ^ (1 / 2 - s) * Λ (1 - s))) ∧ Λ (1 / 2) = 0 := by
  obtain ⟨_, _, _, Λ, Λd, hΛ, hΛd, _, _, hr, hd, hfe⟩ := h
  have hr' (s : ℂ) (hs : 1 < s.re) := hr s hs
  have hd' (s : ℂ) (hs : 1 < s.re) := hd s hs
  simp only [one_mul, (quarticHeckeDatum_arch_native _ _).1, (quarticHeckeDatum_LFun_native _).1] at hr'
  simp only [one_mul, (quarticHeckeDatum_arch_native _ _).2, (quarticHeckeDatum_LFun_native _).2] at hd'
  have hnear : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hsame : Λ = Λd := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hΛ.analyticAt z) (fun z _ => hΛd.analyticAt z)
    filter_upwards [hnear] with s hs
    exact (hr' s hs).trans (hd' s hs).symm
  subst Λd
  have hc : ((quarticHeckeDatumNative quarticIdeleCharacter).center : ℂ) = 1 / 2 := by
    norm_num [quarticHeckeDatumNative, HeckeTate.heckeDatum]
  have href (s : ℂ) : Λ s = -((N : ℂ) ^ (1 / 2 - s) * Λ (1 - s)) := by
    simpa only [hc, show 2 * (1 / 2 : ℂ) = 1 by norm_num, neg_mul, one_mul] using hfe s
  refine ⟨Λ, hΛ, hr', href, ?_⟩
  have hz := href (1 / 2)
  rw [sub_self, Complex.cpow_zero, one_mul, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at hz
  linear_combination hz / 2

end
end MO404462Q1
