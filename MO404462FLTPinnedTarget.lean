import MO404462FLTUpper
import MO404462FLTArtinCenter

namespace MO404462Q1

open OMA.S_mo_404462 LanglandsTunnell.Converse

/-- The exact original target follows from the signed Tate theorem for the
concrete idèle character. All arithmetic and analytic inequalities in this
implication are on the pinned toolchain. -/
theorem target_of_quartic_pinned_native {N : ℝ}
    (h : IsNicePinned (quarticHeckeDatumNative quarticIdeleCharacter)
      (fun _ => 1) (fun _ => 1) (-1) N) : target := by
  obtain ⟨Λ, hΛ, hr, _, hc⟩ := quartic_completed_zero_of_pinned_native h
  obtain ⟨Z, hZ, m, hm, _, hpos⟩ := target_positive_even_of_quartic_completion_native hΛ hr hc
  apply target_of_vanishing_native hZ
  have hA := hZ.1 (1 / 2 : ℂ) (by norm_num)
  apply hA.analyticOrderAt_ne_zero.mp
  rw [hm]
  exact_mod_cast (show m ≠ 0 by omega)

section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

/-- The existential form of Q1 determines the central order of every
continuation agreeing with the ideal series. -/
theorem center_order_two_of_target_native (hq : target) {Z : ℂ → ℂ}
    (hZ : IsDedekindZetaContinuation (AdjoinRoot definingPolynomial) Z) :
    analyticOrderAt Z (1 / 2) = 2 := by
  obtain ⟨_, W, hW, hw, _, _⟩ := hq
  have hcenter : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hz : Z (1 / 2) = 0 := (continuation_eqOn _ hZ hW hcenter).trans hw
  exact (target_center_zero_or_two_native hZ).resolve_left
    ((hZ.1 _ hcenter).analyticOrderAt_ne_zero.mpr hz)

end

end MO404462Q1
