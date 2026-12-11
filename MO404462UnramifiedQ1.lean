import MO404462UnramifiedSign
import MO404462FLTTate
import MO404462ArtinReciprocity
import Theorems.Thm_NumberField_exists_artinSymbol_principalUnit_eq_prod_of_isConj
import Theorems.Thm_NumberField_exists_ne_zero_and_sub_one_mem_and_lt_zero_iff

namespace MO404462Q1

open NumberField NumberField.InfinitePlace IsDedekindDomain OMA.S_mo_404462
open Deep.NTSupply LanglandsTunnell.P2.Artin
open P2MW.S_NumberField_exists_artinSymbol_principalUnit_eq_prod_of_isConj.RecipSign
open scoped NumberField Classical IsMulCommutative

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase
private abbrev K := AdjoinRoot definingPolynomial
private abbrev G := K ≃ₐ[M] K
private abbrev χ := quarticGaloisCharacter

private theorem quartic_inertia_bot (v : HeightOneSpectrum (𝓞 M)) :
    (primeAbove M K v).inertia G = ⊥ := by
  let q := primeAbove M K v
  have : Algebra.IsUnramifiedAt (𝓞 M) q := quarticBase_isUnramifiedAt q
  change q.inertia G = ⊥
  apply (Subgroup.eq_bot_iff_card _).mpr
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal q,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal q G]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-- The ray modulus built from ramified finite primes is the unit ideal. -/
private theorem quartic_ray_modulus_top : cmod M K = ⊤ := by
  have hempty : ramified M K = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_ramified M K).mp hv (quartic_inertia_bot v)
  simp [cmod, modulus, hempty, Ideal.one_eq_top]

private theorem quartic_totally_positive_symbol (I : Ideal (𝓞 M)) (a : 𝓞 M) (ha : a ≠ 0)
    (hc : principalUnit M a ha ∈ coprimeToModulus M I)
    (hp : ∀ τ : M →+* ℝ, 0 < τ (a : M)) :
    χ (artinSymbol M K I ⟨principalUnit M a ha, hc⟩) = 1 := by
  have hr := raySymbol_eq_one_of_totallyPositive M K a ha
    (by rw [quartic_ray_modulus_top]; trivial) hp
  rw [raySymbol_principal_eq_artinSymbol M K a ha hc] at hr
  rw [hr, map_one]

theorem quartic_principal_ideles_unramified (u : Mˣ) :
    quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M u) = 1 := by
  obtain ⟨η, _, hη⟩ := quarticIdeleClassCharacter_of_artinSymbol_sign
    (MO404462UnramifiedSign.principal_sign M K χ
      (NumberField.exists_artinSymbol_principalUnit_eq_prod_of_isConj M K)
      (NumberField.exists_ne_zero_and_sub_one_mem_and_lt_zero_iff M)
      quartic_totally_positive_symbol ⊤)
  rw [← hη, MonoidHom.comp_apply]
  apply Eq.trans _ (map_one η)
  apply congrArg η
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

theorem q1_native_unramified : target :=
  q1_of_principal_ideles_native quartic_principal_ideles_unramified

#print axioms quartic_principal_ideles_unramified
#print axioms q1_native_unramified

end
end MO404462Q1
