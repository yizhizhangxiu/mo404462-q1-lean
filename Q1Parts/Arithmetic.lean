import MO404462TargetDiscriminant

/-! Arithmetic inputs for the explicit formula on the degree-24 root field. -/

namespace Q1Parts

open NumberField NumberField.InfinitePlace OMA.S_mo_404462 MO404462Q1
open scoped NumberField

theorem irreducible : Irreducible definingPolynomial := definingPolynomial_irreducible

local instance : Fact (Irreducible definingPolynomial) := ⟨irreducible⟩
private abbrev K := AdjoinRoot definingPolynomial

/-- Eight distinct primes, their norms and the product ideal above a rational prime. -/
def EightPrimesAbove (p : ℕ) : Prop :=
  ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    (∀ i, Ideal.absNorm (P i).asIdeal = p ^ 3) ∧
      (∏ i, (P i).asIdeal) = Ideal.span {(p : 𝓞 K)}

theorem arithmetic :
    (nrRealPlaces K = 0 ∧ nrComplexPlaces K = 12) ∧
    |discr K| = (163 : ℤ)^16 ∧ EightPrimesAbove 2 ∧ EightPrimesAbove 3 :=
  ⟨definingPolynomial_signature irreducible, target_discriminant_abs,
    target_prime_factorization_two, target_prime_factorization_three⟩

end Q1Parts
