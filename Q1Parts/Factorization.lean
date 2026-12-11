import Q1Parts.Arithmetic
import Q1Parts.SignedEquation
import MO404462FLTArtinCenter

/-! Continue the square of the quartic Artin factor to the center. -/

namespace Q1Parts

open MO404462Q1 OMA.S_mo_404462 Set

local instance : Fact (Irreducible definingPolynomial) := ⟨irreducible⟩

theorem squareFactor {Z T : ℂ → ℂ}
    (hZ : IsDedekindZetaContinuation (AdjoinRoot definingPolynomial) Z)
    (hT : IsDedekindZetaContinuation QuadraticFixedField T) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ L (1 / 2) = 0 ∧
      (∀ s : ℂ, 1 < s.re → L s = quarticEuler quarticArtinPrimeValue s) ∧
      EqOn Z (fun s => L s ^ 2 * T s) ({1}ᶜ : Set ℂ) := by
  obtain ⟨Λ, hΛ, hr, _, hc⟩ := signedCompletion
  obtain ⟨L, hL, hzero, hEuler, heq, _⟩ :=
    quartic_factorization_center_of_completion_native hZ hT hΛ hr hc
  exact ⟨L, hL, hzero, hEuler, heq⟩

end Q1Parts
