import MO404462QuarticDiscriminant
import Mathlib.FieldTheory.Galois.Basic

/-! The degree-two subextension of the cyclic quartic tower. -/

namespace MO404462Q1

open Polynomial NumberField OMA.S_mo_404462
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

private abbrev K := AdjoinRoot definingPolynomial

private theorem scalarTower_for_inclusion {F E : Type*} [Field F] [Field E] [Algebra F E]
    {S T : IntermediateField F E} (h : S ≤ T) :
    let : Algebra S T := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsScalarTower S T E := by
  let : Algebra S T := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : Algebra QuarticBase QuadraticFixedField :=
  (IntermediateField.inclusion quarticBase_le_quadraticFixedField).toRingHom.toAlgebra

instance : IsScalarTower QuarticBase QuadraticFixedField K :=
  scalarTower_for_inclusion quarticBase_le_quadraticFixedField

theorem quadraticFixedField_degree_over_quarticBase :
    Module.finrank QuarticBase QuadraticFixedField = 2 := by
  have h := Module.finrank_mul_finrank QuarticBase QuadraticFixedField K
  rw [quadraticFixedField_relDegree, quarticBase_relDegree] at h
  omega

instance : Algebra.IsQuadraticExtension QuarticBase QuadraticFixedField :=
  ⟨quadraticFixedField_degree_over_quarticBase⟩

instance : IsScalarTower ℚ QuarticBase QuadraticFixedField :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    ((IntermediateField.inclusion quarticBase_le_quadraticFixedField).commutes a).symm)

theorem quadraticFixedField_differentIdeal_eq_top :
    differentIdeal (𝓞 QuarticBase) (𝓞 QuadraticFixedField) = ⊤ := by
  have ht := quadraticFixedField_discr_natAbs
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow QuarticBase (𝓞 QuarticBase)
    QuadraticFixedField (𝓞 QuadraticFixedField), quarticBase_discr_natAbs,
    quadraticFixedField_degree_over_quarticBase, ← pow_mul] at ht
  apply Ideal.absNorm_eq_one_iff.mp
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 163^(4*2))
    (ht.trans (by rw [one_mul]))

theorem quadraticFixedField_isUnramifiedAt (q : Ideal (𝓞 QuadraticFixedField)) [q.IsMaximal] :
    Algebra.IsUnramifiedAt (𝓞 QuarticBase) q := by
  apply not_dvd_differentIdeal_iff.mp
  rw [quadraticFixedField_differentIdeal_eq_top]
  exact fun h => Ideal.IsMaximal.ne_top ‹q.IsMaximal› (top_unique (Ideal.dvd_iff_le.mp h))

end
end MO404462Q1
