
import MO404462QuarticFrobenius
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! The absolute different of the sextic base is a principal square.
Its square root is fixed by the normalizer of the cyclic quartic group. -/

namespace MO404462Q1

open Polynomial NumberField OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField nonZeroDivisors

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Irreducible (cubic : ℚ[X])) := ⟨cubic_irreducible⟩

private abbrev K := AdjoinRoot definingPolynomial
private abbrev C := AdjoinRoot (cubic : ℚ[X])
private abbrev M := QuarticBase

private theorem cubic_rat_monic : (cubic : ℚ[X]).Monic := by
  unfold cubic
  monicity!

private theorem cubic_int_monic : (cubic : ℤ[X]).Monic := by
  unfold cubic
  monicity!

private theorem cubic_int_map : (cubic : ℤ[X]).map (Int.castRingHom ℚ) = cubic := by simp [cubic]

private def cubicIntegralRoot : 𝓞 C :=
  ⟨AdjoinRoot.root (cubic : ℚ[X]), integral_adjoinRoot cubic_int_monic cubic_int_map⟩

private def cubicDerivativeValue : 𝓞 C :=
  aeval cubicIntegralRoot (cubic : ℤ[X]).derivative

private def cubicDifferentGenerator : 𝓞 C :=
  cubicIntegralRoot ^ 2 + cubicIntegralRoot + 1

private theorem minpoly_cubicIntegralRoot : minpoly ℤ cubicIntegralRoot = (cubic : ℤ[X]) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [cubic_int_map]
  change (minpoly ℤ cubicIntegralRoot).map (algebraMap ℤ ℚ) = (cubic : ℚ[X])
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ C
    (IsIntegralClosure.isIntegral ℤ C cubicIntegralRoot)]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic cubic_rat_monic

private theorem cubicIntegralRoot_relation :
    cubicIntegralRoot ^ 3 - 11*cubicIntegralRoot ^ 2 - 14*cubicIntegralRoot - 1 = 0 := by
  have h := minpoly.aeval ℤ cubicIntegralRoot
  rw [minpoly_cubicIntegralRoot] at h
  simpa [cubic, map_ofNat] using h

private theorem norm_cubicDerivativeValue : Algebra.norm ℤ cubicDerivativeValue = -(163^2) := by
  apply (Int.cast_injective (α := ℚ))
  push_cast
  change algebraMap ℤ ℚ (Algebra.norm ℤ cubicDerivativeValue) = -(163:ℚ)^2
  rw [← Algebra.norm_localization ℤ ℤ⁰ (Rₘ := ℚ) (Sₘ := C) cubicDerivativeValue, cubicDerivativeValue,
    ← aeval_algebraMap_apply C, ← aeval_map_algebraMap ℚ,
    ← derivative_map, show Polynomial.map (algebraMap ℤ ℚ) (cubic : ℤ[X]) = cubic from cubic_int_map]
  let pb := AdjoinRoot.powerBasis cubic_rat_monic.ne_zero
  change Algebra.norm ℚ (aeval pb.gen (cubic : ℚ[X]).derivative) = _
  have hn := (resultant_eq_norm_aeval pb (cubic : ℚ[X]).derivative).symm
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic cubic_rat_monic] at hn
  refine hn.trans ?_
  have hd : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!
  have hpos : 0 < (cubic : ℚ[X]).degree := by
    rw [degree_eq_natDegree cubic_rat_monic.ne_zero, hd]
    decide
  rw [natDegree_derivative, resultant_deriv hpos, hd, cubic_rat_monic.leadingCoeff, mul_one,
    discr_cubicPolynomial]
  norm_num

set_option maxRecDepth 8192 in
private theorem cubic_different_eq_derivative :
    differentIdeal ℤ (𝓞 C) = Ideal.span {cubicDerivativeValue} := by
  let pb := AdjoinRoot.powerBasis cubic_rat_monic.ne_zero
  have hcond := conductor_mul_differentIdeal ℤ ℚ C cubicIntegralRoot pb.adjoin_gen_eq_top
  rw [minpoly_cubicIntegralRoot] at hcond
  change conductor ℤ cubicIntegralRoot * differentIdeal ℤ (𝓞 C) =
    Ideal.span {cubicDerivativeValue} at hcond
  have h := congrArg Ideal.absNorm hcond
  rw [map_mul, absNorm_differentIdeal C, cubic_discr_natAbs, Ideal.absNorm_span_singleton,
    norm_cubicDerivativeValue, Int.natAbs_neg, Int.natAbs_pow] at h
  have htop : conductor ℤ cubicIntegralRoot = ⊤ := by
    apply Ideal.absNorm_eq_one_iff.mp
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (163 : ℕ)^2)
      (h.trans (by rw [one_mul]; rfl))
  exact (Ideal.top_mul (differentIdeal ℤ (𝓞 C))).symm.trans
    ((congrArg (fun J : Ideal (𝓞 C) => J * differentIdeal ℤ (𝓞 C)) htop.symm).trans hcond)

private theorem cubic_different_eq_square :
    differentIdeal ℤ (𝓞 C) = Ideal.span {cubicDifferentGenerator} ^ 2 := by
  let a := cubicIntegralRoot
  have ha : a * (a^2-11*a-14) = 1 := by linear_combination cubicIntegralRoot_relation
  have hb : (a+1) * (-a^2+12*a+2) = 1 := by linear_combination -cubicIntegralRoot_relation
  have hu : IsUnit (a * (a+1)) := (IsUnit.of_mul_eq_one _ ha).mul (IsUnit.of_mul_eq_one _ hb)
  have hδ : cubicDerivativeValue * (a*(a+1)) = cubicDifferentGenerator ^ 2 := by
    have hd : cubicDerivativeValue = 3*a^2-22*a-14 := by
      simp [cubicDerivativeValue, cubic, derivative_sub, derivative_mul,
        derivative_X, derivative_ofNat, map_ofNat, a]
      ring
    rw [hd]
    unfold cubicDifferentGenerator
    change (3*a^2-22*a-14)*(a*(a+1)) = (a^2+a+1)^2
    linear_combination (2*a+1) * cubicIntegralRoot_relation
  rw [cubic_different_eq_derivative, Ideal.span_singleton_pow, ← hδ,
    ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr hu, Ideal.mul_top]

private def cubicEmbedding : C →ₐ[ℚ] M :=
  rootLift (cubic : ℚ[X]) _ cubic_root_in_quarticBase.choose_spec

local instance : Algebra C M := cubicEmbedding.toRingHom.toAlgebra

local instance : IsScalarTower ℚ C M :=
  IsScalarTower.of_algebraMap_eq (fun a => (cubicEmbedding.commutes a).symm)

private theorem cubic_in_quarticBase_relDegree : Module.finrank C M = 2 := by
  have hC : Module.finrank ℚ C = 3 :=
    finrank_quotient_span_eq_natDegree.trans (by unfold cubic; compute_degree!)
  have h := Module.finrank_mul_finrank ℚ C M
  rw [hC, quarticBase_degree] at h
  omega

private theorem cubic_in_quarticBase_unramified : differentIdeal (𝓞 C) (𝓞 M) = ⊤ := by
  have h := quarticBase_discr_natAbs
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow C (𝓞 C) M (𝓞 M),
    cubic_discr_natAbs, cubic_in_quarticBase_relDegree, ← pow_mul] at h
  apply Ideal.absNorm_eq_one_iff.mp
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < (163 : ℕ)^4) (h.trans (by simp))

/-- A generator for the square root of the absolute different of M. -/
def quarticDifferentSquareGenerator : 𝓞 M :=
  algebraMap (𝓞 C) (𝓞 M) cubicDifferentGenerator

theorem quarticDifferent_eq_principal_square :
    differentIdeal ℤ (𝓞 M) = Ideal.span {quarticDifferentSquareGenerator} ^ 2 := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 C) (𝓞 M),
    cubic_in_quarticBase_unramified, Ideal.top_mul, cubic_different_eq_square,
    Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  rfl

theorem quarticDifferentSquareGenerator_fixed :
    RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv quarticDifferentSquareGenerator =
      quarticDifferentSquareGenerator := by
  let x := cubicEmbedding (AdjoinRoot.root (cubic : ℚ[X]))
  have hx : aeval x (cubic : ℚ[X]) = 0 := by
    change aeval (cubicEmbedding (AdjoinRoot.root (cubic : ℚ[X]))) (cubic : ℚ[X]) = 0
    rw [aeval_algHom_apply cubicEmbedding]
    have hz : aeval (AdjoinRoot.root (cubic : ℚ[X]) : C) (cubic : ℚ[X]) = 0 :=
      aeval_adjoinRoot_of_dvd dvd_rfl
    rw [hz, map_zero]
  have hxK : aeval (algebraMap M K x) (cubic : ℚ[X]) = 0 := by
    rw [aeval_algebraMap_apply K, hx, map_zero]
  have hf : quarticBaseNormalizer x = x := by
    apply (algebraMap M K).injective
    change quarticNormalizer (x : K) = (x : K)
    exact cubicRoot_fixed_of_pow_four quarticNormalizer quarticNormalizer_pow_four hxK
  have hy : (quarticDifferentSquareGenerator : M) = x^2+x+1 := by
    let y := AdjoinRoot.root (cubic : ℚ[X])
    change cubicEmbedding (y^2+y+1) = x^2+x+1
    simp only [map_add, map_pow, map_one, x, y]
  apply RingOfIntegers.ext
  rw [RingOfIntegers.mapRingEquiv_apply, hy]
  change quarticBaseNormalizer (x^2+x+1) = x^2+x+1
  simp only [map_add, map_pow, map_one, hf]



open IsDedekindDomain

private def normalizerIntegers : (𝓞 M) ≃+* (𝓞 M) :=
  RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv

private def normalizerIdeals : Ideal (𝓞 M) ≃* Ideal (𝓞 M) where
  toFun I := I.map normalizerIntegers.toRingHom
  invFun I := I.map normalizerIntegers.symm.toRingHom
  left_inv I := by
    change Ideal.map normalizerIntegers.symm.toRingHom (Ideal.map normalizerIntegers.toRingHom I) = I
    rw [Ideal.map_map]
    have h : normalizerIntegers.symm.toRingHom.comp normalizerIntegers.toRingHom = RingHom.id _ := by
      ext1 x
      exact normalizerIntegers.symm_apply_apply x
    rw [h, Ideal.map_id]
  right_inv I := by
    change Ideal.map normalizerIntegers.toRingHom (Ideal.map normalizerIntegers.symm.toRingHom I) = I
    rw [Ideal.map_map]
    have h : normalizerIntegers.toRingHom.comp normalizerIntegers.symm.toRingHom = RingHom.id _ := by
      ext1 x
      exact normalizerIntegers.apply_symm_apply x
    rw [h, Ideal.map_id]
  map_mul' I J := Ideal.map_mul _ I J

private abbrev squareRootDifferentM : Ideal (𝓞 M) := Ideal.span {quarticDifferentSquareGenerator}

private theorem squareRootDifferentM_fixed :
    normalizerIdeals squareRootDifferentM = squareRootDifferentM := by
  change (Ideal.span {quarticDifferentSquareGenerator}).map normalizerIntegers.toRingHom = _
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x : 𝓞 M => Ideal.span {x}) quarticDifferentSquareGenerator_fixed

private theorem prime_multiplicity_fixed
    (v : HeightOneSpectrum (𝓞 M)) :
    _root_.multiplicity (quarticPrimePermutation v).asIdeal squareRootDifferentM =
      _root_.multiplicity v.asIdeal squareRootDifferentM := by
  have hv : normalizerIdeals v.asIdeal = (quarticPrimePermutation v).asIdeal :=
    (Ideal.comap_symm normalizerIntegers).symm
  calc
    _ = _root_.multiplicity (normalizerIdeals v.asIdeal) (normalizerIdeals squareRootDifferentM) := by
      rw [hv, squareRootDifferentM_fixed]
    _ = _ := multiplicity_map_eq normalizerIdeals

private def quarticPrimeCharacterUnit (v : HeightOneSpectrum (𝓞 M)) : ℂˣ :=
  quarticGaloisCharacter (quarticFrobenius v)

private theorem quarticPrimeCharacterUnit_inversion (v : HeightOneSpectrum (𝓞 M)) :
    quarticPrimeCharacterUnit (quarticPrimePermutation v) = (quarticPrimeCharacterUnit v)⁻¹ := by
  apply Units.ext
  simpa only [quarticPrimeCharacterUnit, quarticArtinPrimeValue, Units.val_inv_eq_inv_val] using quarticArtinPrimeValue_inversion v

/-- The product of the quartic Frobenius values on an integral ideal,
counted with multiplicity. -/
def quarticIdealArtinValue (I : Ideal (𝓞 M)) : ℂˣ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 M), quarticPrimeCharacterUnit v ^
    (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal

theorem quarticFactorCount (v : HeightOneSpectrum (𝓞 M)) {I : Ideal (𝓞 M)} (hI : I ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal = _root_.multiplicity v.asIdeal I := by
  have he := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI
  rw [normalize_eq v.asIdeal] at he
  exact Nat.cast_injective (R := ℕ∞)
    (he.symm.trans (finiteMultiplicity_of_emultiplicity_eq_natCast he).emultiplicity_eq_multiplicity)

theorem quarticFractionalCount (v : HeightOneSpectrum (𝓞 M)) {I : Ideal (𝓞 M)} (hI : I ≠ 0) :
    FractionalIdeal.count M v (I : FractionalIdeal (𝓞 M)⁰ M) = (_root_.multiplicity v.asIdeal I : ℤ) := by
  rw [FractionalIdeal.count_well_defined M (J := I) (a := 1), Ideal.span_singleton_one,
    ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one,
    Associates.count_zero v.associates_irreducible, Nat.cast_zero, sub_zero,
    Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot, quarticFactorCount v hI]
  · simpa only [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  · simp

theorem quarticIdealArtinValue_of_ne_zero {I : Ideal (𝓞 M)} (hI : I ≠ 0) :
    quarticIdealArtinValue I = ∏ᶠ v : HeightOneSpectrum (𝓞 M),
      quarticGaloisCharacter (quarticFrobenius v) ^ _root_.multiplicity v.asIdeal I := by
  apply finprod_congr
  intro v
  let : v.asIdeal.IsPrime := v.isPrime
  change _ ^ (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal = _ ^ _
  congr 1
  exact quarticFactorCount v hI

theorem quarticIdealArtinValue_pow (I : Ideal (𝓞 M)) (n : ℕ) :
    quarticIdealArtinValue (I^n) = quarticIdealArtinValue I ^ n := by
  unfold quarticIdealArtinValue
  have h : Function.HasFiniteSupport (fun v : HeightOneSpectrum (𝓞 M) =>
      (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal) :=
    (UniqueFactorizationMonoid.normalizedFactors I).hasFiniteSupport_count.comp_of_injective
      HeightOneSpectrum.asIdeal_injective
  rw [finprod_pow (h.hasFiniteMulSupport_fun_pow quarticPrimeCharacterUnit)]
  apply finprod_congr
  intro v
  rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul, mul_comm n, pow_mul]

private theorem squareRootDifferentM_artin_inv :
    quarticIdealArtinValue squareRootDifferentM =
      (quarticIdealArtinValue squareRootDifferentM)⁻¹ := by
  have hne : squareRootDifferentM ≠ 0 := by
    intro h
    have hd := quarticDifferent_eq_principal_square
    change differentIdeal ℤ (𝓞 M) = squareRootDifferentM ^ 2 at hd
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hd
    exact differentIdeal_ne_bot hd
  rw [quarticIdealArtinValue_of_ne_zero hne]
  rw [← finprod_inv_distrib]
  conv_lhs => rw [← finprod_comp_equiv quarticPrimePermutation]
  apply finprod_congr
  intro v
  change quarticPrimeCharacterUnit (quarticPrimePermutation v) ^ _ = (quarticPrimeCharacterUnit v ^ _)⁻¹
  rw [prime_multiplicity_fixed, quarticPrimeCharacterUnit_inversion, inv_pow]

/-- The absolute different evaluates to one under the concrete quartic
Artin character. This is the finite product in the unramified Tate formula. -/
theorem quarticDifferent_artinValue :
    quarticIdealArtinValue (differentIdeal ℤ (𝓞 M)) = 1 := by
  rw [quarticDifferent_eq_principal_square, quarticIdealArtinValue_pow, pow_two]
  calc
    _ = quarticIdealArtinValue squareRootDifferentM *
        (quarticIdealArtinValue squareRootDifferentM)⁻¹ := congrArg
          (fun z => quarticIdealArtinValue squareRootDifferentM * z) squareRootDifferentM_artin_inv
    _ = 1 := mul_inv_cancel _

/-- The same finite root product in the integer exponent normalization of
the local additive character levels. -/
theorem quarticDifferent_localPowerProduct :
    (∏ᶠ v : HeightOneSpectrum (𝓞 M), quarticArtinPrimeValue v ^
      FractionalIdeal.count M v (differentIdeal ℤ (𝓞 M))) = 1 := by
  let D := differentIdeal ℤ (𝓞 M)
  have hD : D ≠ 0 := differentIdeal_ne_bot
  calc
    _ = (quarticIdealArtinValue D : ℂ) := by
      rw [quarticIdealArtinValue_of_ne_zero hD]
      change _ = (Units.coeHom ℂ) (∏ᶠ v : HeightOneSpectrum (𝓞 M),
        quarticPrimeCharacterUnit v ^ _root_.multiplicity v.asIdeal D)
      rw [(Units.coeHom ℂ).map_finprod_of_injective Units.val_injective]
      apply finprod_congr
      intro v
      let : v.asIdeal.IsPrime := v.isPrime
      rw [quarticFractionalCount v hD, zpow_natCast]
      exact ((Units.coeHom ℂ).map_pow (quarticPrimeCharacterUnit v) _).symm
    _ = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) quarticDifferent_artinValue

end
end MO404462Q1
