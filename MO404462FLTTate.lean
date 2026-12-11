import MO404462FLTPinnedTarget
import Theorems.Thm_LanglandsTunnell_HeckeTate_isNicePinned_heckeDatum

namespace MO404462Q1

open NumberField NumberField.InfinitePlace OMA.S_mo_404462
open LanglandsTunnell LanglandsTunnell.Converse LanglandsTunnell.HeckeTate
open scoped NumberField Classical

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase

/-- Tate's theorem specialized to the six real places of the sextic base. -/
theorem quartic_isNicePinned_of_admissible_native
    (hadm : IsAdmissibleTwist M quarticIdeleCharacter) :
    IsNicePinned (quarticHeckeDatumNative quarticIdeleCharacter) (fun _ => 1) (fun _ => 1)
      (-1) (heckeConductor M quarticIdeleCharacter) := by
  rw [← quartic_hecke_root_native]
  let w : InfinitePlace M := Classical.ofNonempty
  exact isNicePinned_heckeDatum M quarticIdeleCharacter hadm
    (quartic_idele_nontrivial_normOne_native _ w (quartic_arch_restriction_native w))
    (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)
    (fun v _ => by
      rw [show ((1 : ZMod 2).val : ℤ) = 1 by decide]
      exact quartic_arch_restriction_native v)
    (fun v hv => (not_isComplex_iff_isReal.mpr (quarticBase_isTotallyReal.isReal v) hv).elim)

/-- Triviality on the diagonally embedded units of the number field suffices
for the original Q1. Continuity and unitarity of this character are proved. -/
theorem q1_of_principal_ideles_native
    (h : ∀ u : Mˣ, quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M u) = 1) :
    target := by
  apply target_of_quartic_pinned_native
  apply quartic_isNicePinned_of_admissible_native
  exact ⟨h, quarticIdeleCharacter_continuous, quarticIdeleCharacter_unitary⟩

#print axioms LanglandsTunnell.HeckeTate.isNicePinned_heckeDatum
#print axioms quartic_isNicePinned_of_admissible_native
#print axioms q1_of_principal_ideles_native

end
end MO404462Q1
