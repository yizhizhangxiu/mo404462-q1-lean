import MO404462UnramifiedQ1

namespace MO404462Q1

open NumberField NumberField.InfinitePlace OMA.S_mo_404462
open LanglandsTunnell LanglandsTunnell.Converse LanglandsTunnell.HeckeTate
open scoped NumberField Classical

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase
private abbrev K := AdjoinRoot definingPolynomial

theorem quartic_idele_admissible_native : IsAdmissibleTwist M quarticIdeleCharacter :=
  ⟨quartic_principal_ideles_unramified, quarticIdeleCharacter_continuous, quarticIdeleCharacter_unitary⟩

theorem quartic_isNicePinned_native :
    IsNicePinned (quarticHeckeDatumNative quarticIdeleCharacter) (fun _ => 1) (fun _ => 1)
      (-1) (heckeConductor M quarticIdeleCharacter) :=
  quartic_isNicePinned_of_admissible_native quartic_idele_admissible_native

/-- The signed functional equation and central vanishing for the entire
completion of the actual quartic Euler product. -/
theorem quartic_completed_zero_native :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      (∀ s : ℂ, 1 < s.re →
        Λ s = Complex.Gammaℝ (s + 1)^6 * quarticEuler quarticArtinPrimeValue s) ∧
      (∀ s : ℂ, Λ s = -((heckeConductor M quarticIdeleCharacter : ℂ) ^ (1 / 2 - s) *
        Λ (1 - s))) ∧ Λ (1 / 2) = 0 :=
  quartic_completed_zero_of_pinned_native quartic_isNicePinned_native

theorem target_positive_even_native :
    ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation K Z ∧
      ∃ m : ℕ, analyticOrderAt Z (1 / 2) = (m : ℕ∞) ∧ Even m ∧ 2 ≤ m := by
  obtain ⟨Λ, hΛ, hr, _, hc⟩ := quartic_completed_zero_native
  exact target_positive_even_of_quartic_completion_native hΛ hr hc

end
end MO404462Q1
