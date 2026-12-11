import MO404462FLTContinuation

/-! Existence of the analytic continuations used for both fields in the Artin factorization. -/

namespace Q1Parts

open OMA.S_mo_404462 MO404462Q1

theorem continuation (F : Type) [Field F] [NumberField F] :
    ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation F Z := by
  obtain ⟨Z, hZ, _⟩ := exists_zeta_even_order_native F
  exact ⟨Z, hZ⟩

end Q1Parts
