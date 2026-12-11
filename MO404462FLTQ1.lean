import MO404462FLTPinnedTarget
import MO404462FLTHecke

namespace MO404462Q1

open OMA.S_mo_404462

/-- The exact Q1 conclusion for the number field defined by the given polynomial. -/
theorem q1_native : target := target_of_quartic_pinned_native quartic_isNicePinned_native

section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

/-- The order is exactly two for any representative of the analytic continuation. -/
theorem q1_center_order_native {Z : ℂ → ℂ}
    (hZ : IsDedekindZetaContinuation (AdjoinRoot definingPolynomial) Z) :
    analyticOrderAt Z (1 / 2) = 2 :=
  center_order_two_of_target_native q1_native hZ

end

#print axioms NumberField.exists_artinSymbol_principalUnit_eq_prod_of_isConj
#print axioms quartic_principal_ideles_unramified
#print axioms LanglandsTunnell.HeckeTate.isNicePinned_heckeDatum
#print axioms quartic_idele_admissible_native
#print axioms quartic_isNicePinned_native
#print axioms q1_native
#print axioms q1_center_order_native

end MO404462Q1
