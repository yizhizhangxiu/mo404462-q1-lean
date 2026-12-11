
import MO404462QuarticReal
import MO404462QuarticFrobenius

/-! At each real place of the sextic base the quartic character is odd. -/

namespace MO404462Q1

open Polynomial OMA.S_mo_404462 NumberField NumberField.InfinitePlace
open scoped NumberField BigOperators Classical

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

private abbrev K := AdjoinRoot definingPolynomial
private abbrev M := QuarticBase
private abbrev G := K ≃ₐ[M] K

theorem quarticBase_realPlaces : nrRealPlaces M = 6 := by
  let : IsTotallyReal M := quarticBase_isTotallyReal
  rw [← IsTotallyReal.finrank, quarticBase_degree]

/-- The quartic character of complex conjugation is the sign character at
each real embedding of the base. -/
theorem quarticCharacter_conjugation (φ : K →+* ℂ) :
    ∃ g : G, ComplexEmbedding.IsConj φ g ∧ (quarticGaloisCharacter g : ℂ) = -1 := by
  let : IsTotallyReal M := quarticBase_isTotallyReal
  let : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
    (definingPolynomial_signature definingPolynomial_irreducible).1
  have he : φ.comp (algebraMap M K) = (ComplexEmbedding.conjugate φ).comp (algebraMap M K) :=
    (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap M K)))).symm
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ
    (ComplexEmbedding.conjugate φ) he
  have hg : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  have hnr : ¬ ComplexEmbedding.IsReal φ := by
    intro hr
    have hc := IsTotallyComplex.isComplex (InfinitePlace.mk φ)
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr hc) (InfinitePlace.isReal_mk_iff.mpr hr)
  have hne : σ.symm ≠ 1 := (ComplexEmbedding.isConj_ne_one_iff hg).mpr hnr
  have ho := ComplexEmbedding.orderOf_isConj_two_of_ne_one hg hne
  let χ := (Units.coeHom ℂ).comp quarticGaloisCharacter
  have hs : χ σ.symm ^ 2 = 1 := by
    rw [← map_pow, ← ho, pow_orderOf_eq_one, map_one]
  have hv : χ σ.symm ≠ 1 := by
    intro h
    apply hne
    apply quarticGaloisCharacter_injective
    apply Units.val_injective
    simpa only [χ, MonoidHom.comp_apply, Units.coeHom_apply, map_one, Units.val_one] using h
  have hp : (χ σ.symm - 1) * (χ σ.symm + 1) = 0 := by linear_combination hs
  exact ⟨σ.symm, hg, eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hv))⟩

/-- The product of the six real local signs in the odd normalization. -/
theorem quarticArchimedeanSign :
    (∏ _ : {w : InfinitePlace M // w.IsReal}, Complex.I) = -1 := by
  classical
  rw [Finset.prod_const, Finset.card_univ]
  change Complex.I ^ nrRealPlaces M = -1
  rw [quarticBase_realPlaces, show (6 : ℕ) = 2*3 from rfl, pow_mul, Complex.I_sq]
  norm_num

end
end MO404462Q1
