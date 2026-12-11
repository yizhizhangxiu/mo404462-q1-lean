import MO404462UnramifiedQ1

/-! The quartic character is a continuous unitary character trivial on principal idèles. -/

namespace Q1Parts

open NumberField OMA.S_mo_404462 MO404462Q1
open LanglandsTunnell LanglandsTunnell.Converse LanglandsTunnell.HeckeTate

theorem admissible : IsAdmissibleTwist QuarticBase quarticIdeleCharacter :=
  ⟨quartic_principal_ideles_unramified, quarticIdeleCharacter_continuous,
    quarticIdeleCharacter_unitary⟩

end Q1Parts
