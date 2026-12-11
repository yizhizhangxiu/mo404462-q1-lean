import MO404462QuarticLocalEuler
import MO404462QuadraticFrobenius

/-! Local Frobenius factors for the quartic tower. -/

namespace MO404462Q1

open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

open OMA.S_mo_404462

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev K24 := AdjoinRoot definingPolynomial

private theorem exists_primeAbove_in_tower (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) :
    ∃ q : HeightOneSpectrum (𝓞 L), q.asIdeal.LiesOver p.asIdeal := by
  obtain ⟨q⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 L) p.asIdeal
  exact ⟨⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot q.2⟩, q.2.2⟩

/-- Euler factor over a prime of the sextic field, including the quadratic
fixed field and both primitive quartic characters. -/
theorem quartic_tower_local_identity (p : HeightOneSpectrum (𝓞 QuarticBase)) (s : ℂ) :
    towerEulerFactor QuarticBase K24 p s =
      towerEulerFactor QuarticBase QuadraticFixedField p s *
        ((1 - quarticArtinPrimeValue p * (Ideal.absNorm p.asIdeal : ℂ)^(-s))⁻¹ *
         (1 - (quarticArtinPrimeValue p)⁻¹ * (Ideal.absNorm p.asIdeal : ℂ)^(-s))⁻¹) := by
  obtain ⟨q, hq⟩ := exists_primeAbove_in_tower QuarticBase K24 p
  obtain ⟨r, hr⟩ := exists_primeAbove_in_tower QuarticBase QuadraticFixedField p
  let : q.asIdeal.LiesOver p.asIdeal := hq
  let : r.asIdeal.LiesOver p.asIdeal := hr
  let : Algebra.IsUnramifiedAt (𝓞 QuarticBase) q.asIdeal :=
    quarticBase_isUnramifiedAt q.asIdeal
  let : Algebra.IsUnramifiedAt (𝓞 QuarticBase) r.asIdeal :=
    quadraticFixedField_isUnramifiedAt r.asIdeal
  rw [towerEulerFactor_unramified QuarticBase K24 p q,
    towerEulerFactor_unramified QuarticBase QuadraticFixedField p r,
    quarticBase_relDegree, quadraticFixedField_degree_over_quarticBase,
    ← quarticArtinPrimeValue_order p q, quadraticFixedField_inertiaDeg p r hr]
  exact quartic_localEulerFactor _ _ (quarticArtinPrimeValue_pow_four p)

end
end MO404462Q1
