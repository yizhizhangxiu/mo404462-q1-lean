import MO404462QuarticFrobenius


/-! The two reciprocal quartic Euler products agree by reindexing the primes. -/

namespace MO404462Q1

open NumberField IsDedekindDomain OMA.S_mo_404462
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

/-- The Euler product of a prime character of the sextic fixed field. -/
def quarticEuler (χ : HeightOneSpectrum (𝓞 QuarticBase) → ℂ) (s : ℂ) : ℂ :=
  ∏' p : HeightOneSpectrum (𝓞 QuarticBase),
    (1 - χ p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹

theorem quarticEuler_inverse_eq (χ : HeightOneSpectrum (𝓞 QuarticBase) → ℂ)
    (hχ : ∀ p, χ (quarticPrimePermutation p) = (χ p)⁻¹) (s : ℂ) :
    quarticEuler (fun p => (χ p)⁻¹) s = quarticEuler χ s := by
  unfold quarticEuler
  rw [← quarticPrimePermutation.tprod_eq
    (fun p => (1 - χ p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)]
  apply tprod_congr
  intro p
  rw [hχ, quarticPrimePermutation_norm]

end
end MO404462Q1
