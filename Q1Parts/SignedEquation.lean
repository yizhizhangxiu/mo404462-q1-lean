import Q1Parts.Reciprocity

/-! The signed functional equation forces a zero of the completed quartic Euler product. -/

namespace Q1Parts

open MO404462Q1 LanglandsTunnell.HeckeTate

theorem signedCompletion :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      (∀ s : ℂ, 1 < s.re → Λ s = Complex.Gammaℝ (s + 1)^6 * quarticEuler quarticArtinPrimeValue s) ∧
      (∀ s : ℂ, Λ s = -((heckeConductor QuarticBase quarticIdeleCharacter : ℂ) ^ (1 / 2 - s) *
        Λ (1 - s))) ∧ Λ (1 / 2) = 0 := by
  obtain ⟨Λ, hΛ, hright, hFE, _⟩ := quartic_completed_zero_of_pinned_native
    (quartic_isNicePinned_of_admissible_native admissible)
  refine ⟨Λ, hΛ, hright, hFE, ?_⟩
  have h := hFE (1 / 2)
  rw [sub_self, Complex.cpow_zero, one_mul, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  linear_combination h / 2

end Q1Parts
