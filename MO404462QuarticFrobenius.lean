
import MO404462QuarticDiscriminant
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois

/-! Arithmetic Frobenius and the primitive quartic character for the
concrete cyclic extension. -/

namespace MO404462Q1

open Polynomial NumberField IsDedekindDomain OMA.S_mo_404462
open scoped NumberField Pointwise

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

def quarticPrimePermutation :
    HeightOneSpectrum (𝓞 QuarticBase) ≃ HeightOneSpectrum (𝓞 QuarticBase) :=
  HeightOneSpectrum.equivOfRingEquiv
    (RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv)

@[simp]
theorem quarticPrimePermutation_norm (p : HeightOneSpectrum (𝓞 QuarticBase)) :
    Ideal.absNorm (quarticPrimePermutation p).asIdeal = Ideal.absNorm p.asIdeal := by
  let e := RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv
  have hm : (quarticPrimePermutation p).asIdeal = p.asIdeal.map (e : 𝓞 QuarticBase →+* 𝓞 QuarticBase) :=
    Ideal.comap_symm e
  simp only [idealAbsNorm_eq_natCard]
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ e hm).toEquiv).symm

private abbrev K := AdjoinRoot definingPolynomial
private abbrev M := QuarticBase
private abbrev G := K ≃ₐ[M] K
private abbrev H := Subgroup.zpowers quarticGenerator

private def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private theorem iUnit_order : orderOf iUnit = 4 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    have he := congrArg (fun u : ℂˣ => (u : ℂ)) h
    change Complex.I^2 = 1 at he
    rw [Complex.I_sq] at he
    norm_num at he
  · apply Units.ext
    change Complex.I^4 = 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num

private theorem exponent_exists (g : H) : ∃ n : ℕ, quarticGenerator ^ n = (g : K ≃ₐ[ℚ] K) :=
  (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr g.property)

private def subgroupCharacterValue (g : H) : ℂˣ :=
  iUnit ^ (exponent_exists g).choose

private theorem subgroupCharacterValue_of_pow (g : H) {n : ℕ}
    (h : quarticGenerator ^ n = (g : K ≃ₐ[ℚ] K)) :
    subgroupCharacterValue g = iUnit ^ n := by
  have he := (exponent_exists g).choose_spec.trans h.symm
  have hm := pow_eq_pow_iff_modEq.mp he
  rw [quarticGenerator_order] at hm
  change iUnit ^ (exponent_exists g).choose = iUnit ^ n
  apply pow_eq_pow_iff_modEq.mpr
  rw [iUnit_order]
  exact hm

private def subgroupCharacter : H →* ℂˣ where
  toFun := subgroupCharacterValue
  map_one' := (subgroupCharacterValue_of_pow 1 (n := 0) (by simp)).trans (pow_zero _)
  map_mul' g h := by
    obtain ⟨n, hn⟩ := exponent_exists g
    obtain ⟨m, hm⟩ := exponent_exists h
    rw [subgroupCharacterValue_of_pow g hn, subgroupCharacterValue_of_pow h hm, ← pow_add]
    apply subgroupCharacterValue_of_pow
    rw [pow_add, hn, hm]
    rfl

private theorem subgroupCharacter_injective : Function.Injective subgroupCharacter := by
  intro g h he
  obtain ⟨n, hn⟩ := exponent_exists g
  obtain ⟨m, hm⟩ := exponent_exists h
  change subgroupCharacterValue g = subgroupCharacterValue h at he
  rw [subgroupCharacterValue_of_pow g hn, subgroupCharacterValue_of_pow h hm] at he
  have hd := pow_eq_pow_iff_modEq.mp he
  rw [iUnit_order] at hd
  have hp : quarticGenerator ^ n = quarticGenerator ^ m := by
    apply pow_eq_pow_iff_modEq.mpr
    rw [quarticGenerator_order]
    exact hd
  exact Subtype.ext (hn.symm.trans (hp.trans hm))

/-- The faithful character sending the generator of the quartic group to i. -/
def quarticGaloisCharacter : G →* ℂˣ :=
  subgroupCharacter.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.toMonoidHom

theorem quarticGaloisCharacter_injective : Function.Injective quarticGaloisCharacter :=
  subgroupCharacter_injective.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.injective

private def frobAtTop (q : HeightOneSpectrum (𝓞 K)) : G :=
  let : Finite ((𝓞 K) ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  arithFrobAt (𝓞 M) G q.asIdeal

private theorem frobAtTop_spec (q : HeightOneSpectrum (𝓞 K)) :
    IsArithFrobAt (𝓞 M) (frobAtTop q) q.asIdeal := by
  let : Finite ((𝓞 K) ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  exact IsArithFrobAt.arithFrobAt (𝓞 M) G q.asIdeal

private def primeAbove (p : HeightOneSpectrum (𝓞 M)) : Ideal.primesOver p.asIdeal (𝓞 K) :=
  Classical.choice (Ideal.nonempty_primesOver p.asIdeal)

private def primeAboveSpectrum (p : HeightOneSpectrum (𝓞 M)) : HeightOneSpectrum (𝓞 K) :=
  ⟨(primeAbove p).1, (primeAbove p).2.1,
    Ideal.ne_bot_of_mem_primesOver p.ne_bot (primeAbove p).2⟩

/-- Arithmetic Frobenius of a finite prime of the sextic field. -/
def quarticFrobenius (p : HeightOneSpectrum (𝓞 M)) : G :=
  frobAtTop (primeAboveSpectrum p)

set_option maxHeartbeats 1000000 in
theorem quarticFrobenius_eq_of_liesOver (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) (hq : q.asIdeal.LiesOver p.asIdeal) :
    quarticFrobenius p = frobAtTop q := by
  let q₀ := primeAboveSpectrum p
  let : Finite ((𝓞 K) ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  let : Finite ((𝓞 K) ⧸ q₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q₀.ne_bot
  have hq₀ : q₀.asIdeal.LiesOver p.asIdeal := (primeAbove p).2.2
  have he := isConj_arithFrobAt (R := 𝓞 M) (G := G) (Q := q₀.asIdeal) q.asIdeal
    (hq₀.over.symm.trans hq.over)
  obtain ⟨t, ht⟩ := isConj_iff.mp he
  change t * frobAtTop q₀ * t⁻¹ = frobAtTop q at ht
  rw [mul_comm' t (frobAtTop q₀), mul_inv_cancel_right] at ht
  exact ht

/-- The Frobenius of a base prime acts by its residue-field cardinality power
at any extension prime above it. -/
theorem quarticFrobenius_spec (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) (h : q.asIdeal.LiesOver p.asIdeal) :
    IsArithFrobAt (𝓞 M) (quarticFrobenius p) q.asIdeal := by
  rw [quarticFrobenius_eq_of_liesOver p q h]
  exact frobAtTop_spec q

set_option maxHeartbeats 1000000 in
theorem orderOf_arithFrobAt_of_unramified
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (p : HeightOneSpectrum (𝓞 F)) (q : HeightOneSpectrum (𝓞 L))
    [hqp : q.asIdeal.LiesOver p.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) q.asIdeal]
    {g : L ≃ₐ[F] L} (hg : IsArithFrobAt (𝓞 F) g q.asIdeal) :
    orderOf g = q.asIdeal.inertiaDeg (𝓞 F) := by
  let P := p.asIdeal
  let Q := q.asIdeal
  let G := L ≃ₐ[F] L
  let : Finite ((𝓞 F) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let : Finite ((𝓞 L) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  let : Field ((𝓞 F) ⧸ P) := Ideal.Quotient.field P
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype ((𝓞 F) ⧸ P) := Fintype.ofFinite _
  have hi : Q.inertia G = ⊥ := by
    apply (Subgroup.eq_bot_iff_card _).mpr
    rw [Ideal.card_inertia_eq_ramificationIdxIn P Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q G]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  let d : MulAction.stabilizer G Q := ⟨g, hg.mem_stabilizer⟩
  let φ := Ideal.Quotient.stabilizerHom Q P G
  have hφ : φ d = FiniteField.frobeniusAlgEquivOfAlgebraic
      ((𝓞 F) ⧸ P) ((𝓞 L) ⧸ Q) := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk Q (g • x) =
      Ideal.Quotient.mk Q x ^ Fintype.card ((𝓞 F) ⧸ P)
    have hx := hg.mk_apply x
    rw [show Q.under (𝓞 F) = P from hqp.over.symm, Nat.card_eq_fintype_card] at hx
    exact hx
  have horder : orderOf g = orderOf (φ d) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    rw [← map_pow]
    change g ^ n = 1 ↔ d ^ n ∈ φ.ker
    rw [Ideal.Quotient.ker_stabilizerHom, ← Ideal.coe_mem_inertia, hi]
    rfl
  change orderOf g = Q.inertiaDeg (𝓞 F)
  rw [horder, hφ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact (Ideal.inertiaDeg_eq_of_isMaximal P Q).symm

theorem quarticFrobenius_order (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) [q.asIdeal.LiesOver p.asIdeal] :
    orderOf (quarticFrobenius p) = q.asIdeal.inertiaDeg (𝓞 M) := by
  let : Algebra.IsUnramifiedAt (𝓞 M) q.asIdeal := quarticBase_isUnramifiedAt _
  exact orderOf_arithFrobAt_of_unramified M K p q (quarticFrobenius_spec p q inferInstance)

/-- The value of the primitive quartic character at a finite prime. -/
def quarticArtinPrimeValue (p : HeightOneSpectrum (𝓞 M)) : ℂ :=
  quarticGaloisCharacter (quarticFrobenius p)

set_option maxHeartbeats 1200000 in
theorem quarticArtinPrimeValue_order (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) [q.asIdeal.LiesOver p.asIdeal] :
    orderOf (quarticArtinPrimeValue p) = q.asIdeal.inertiaDeg (𝓞 M) := by
  calc
    orderOf (quarticArtinPrimeValue p) =
        orderOf (quarticGaloisCharacter (quarticFrobenius p)) :=
      by simpa only [quarticArtinPrimeValue, Units.coeHom_apply] using
        orderOf_injective (Units.coeHom ℂ) Units.val_injective
          (quarticGaloisCharacter (quarticFrobenius p))
    _ = orderOf (quarticFrobenius p) :=
      orderOf_injective quarticGaloisCharacter quarticGaloisCharacter_injective _
    _ = q.asIdeal.inertiaDeg (𝓞 M) := quarticFrobenius_order p q

theorem quarticArtinPrimeValue_norm (p : HeightOneSpectrum (𝓞 M)) :
    ‖quarticArtinPrimeValue p‖ = 1 := by
  exact IsOfFinOrder.norm_eq_one
    (((Units.coeHom ℂ).comp quarticGaloisCharacter).isOfFinOrder
      (isOfFinOrder_of_finite (quarticFrobenius p)))



private theorem normalizer_conjugates_galois (g : G) (x : K) :
    (g⁻¹ : G) (quarticNormalizer x) = quarticNormalizer (g x) := by
  let e : H ≃* G := IntermediateField.subgroupEquivAlgEquiv H
  obtain ⟨t, rfl⟩ := e.surjective g
  have he (u : H) (y : K) : e u y = (u : K ≃ₐ[ℚ] K) y := rfl
  rw [← e.map_inv, he, he]
  obtain ⟨n, hn⟩ := exponent_exists t
  have hb : quarticNormalizer * (quarticGenerator ^ n) * quarticNormalizer⁻¹ =
      (quarticGenerator ^ n)⁻¹ := by
    change MulAut.conj quarticNormalizer (quarticGenerator ^ n) = _
    rw [map_pow]
    change (quarticNormalizer * quarticGenerator * quarticNormalizer⁻¹) ^ n = _
    rw [quarticNormalizer_inversion, inv_pow]
  have hc : ((quarticGenerator ^ n)⁻¹) * quarticNormalizer =
      quarticNormalizer * (quarticGenerator ^ n) := by
    rw [← hb]
    group
  change ((t : K ≃ₐ[ℚ] K)⁻¹ * quarticNormalizer) x =
    (quarticNormalizer * (t : K ≃ₐ[ℚ] K)) x
  rw [← hn, hc]

private def topNormalizerIntegers := RingOfIntegers.mapRingEquiv quarticNormalizer.toRingEquiv

private def baseNormalizerIntegers := RingOfIntegers.mapRingEquiv quarticBaseNormalizer.toRingEquiv

private def topPrimePermutation :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K) :=
  HeightOneSpectrum.equivOfRingEquiv topNormalizerIntegers

private theorem topPrimePermutation_liesOver (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) (h : q.asIdeal.LiesOver p.asIdeal) :
    (topPrimePermutation q).asIdeal.LiesOver (quarticPrimePermutation p).asIdeal := by
  have hc : topNormalizerIntegers.symm.toRingHom.comp (algebraMap (𝓞 M) (𝓞 K)) =
      (algebraMap (𝓞 M) (𝓞 K)).comp baseNormalizerIntegers.symm.toRingHom := by
    ext x
    rfl
  constructor
  change p.asIdeal.comap baseNormalizerIntegers.symm.toRingHom =
    (q.asIdeal.comap topNormalizerIntegers.symm.toRingHom).comap (algebraMap (𝓞 M) (𝓞 K))
  rw [Ideal.comap_comap, hc, ← Ideal.comap_comap, ← Ideal.under, ← h.over]

private theorem unramified_frob_eq (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 K)) [hqp : q.asIdeal.LiesOver p.asIdeal]
    {g h : G} (hg : IsArithFrobAt (𝓞 M) g q.asIdeal) (hh : IsArithFrobAt (𝓞 M) h q.asIdeal) :
    g = h := by
  let : Algebra.IsUnramifiedAt (𝓞 M) q.asIdeal := quarticBase_isUnramifiedAt q.asIdeal
  have hi : q.asIdeal.inertia G = ⊥ := by
    apply (Subgroup.eq_bot_iff_card _).mpr
    rw [Ideal.card_inertia_eq_ramificationIdxIn p.asIdeal q.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q.asIdeal G]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hm := hg.mul_inv_mem_inertia hh
  rw [hi, Subgroup.mem_bot] at hm
  exact mul_inv_eq_one.mp hm

set_option maxHeartbeats 1200000 in
theorem quarticFrobenius_inversion (p : HeightOneSpectrum (𝓞 M)) :
    quarticFrobenius (quarticPrimePermutation p) = (quarticFrobenius p)⁻¹ := by
  let q := primeAboveSpectrum p
  let q' := topPrimePermutation q
  let p' := quarticPrimePermutation p
  have hq : q.asIdeal.LiesOver p.asIdeal := (primeAbove p).2.2
  let : q'.asIdeal.LiesOver p'.asIdeal := topPrimePermutation_liesOver p q hq
  have hp' : q'.asIdeal.under (𝓞 M) = p'.asIdeal :=
    (show q'.asIdeal.LiesOver p'.asIdeal from inferInstance).over.symm
  have hcard : Nat.card ((𝓞 M) ⧸ q'.asIdeal.under (𝓞 M)) =
      Nat.card ((𝓞 M) ⧸ q.asIdeal.under (𝓞 M)) := by
    rw [hp', hq.over.symm, ← idealAbsNorm_eq_natCard, ← idealAbsNorm_eq_natCard]
    exact quarticPrimePermutation_norm p
  change quarticFrobenius p' = (frobAtTop q)⁻¹
  rw [quarticFrobenius_eq_of_liesOver p' q' inferInstance]
  apply unramified_frob_eq p' q' (frobAtTop_spec q')
  intro x
  have hsmul : topNormalizerIntegers
      (frobAtTop q • topNormalizerIntegers.symm x) = (frobAtTop q)⁻¹ • x := by
    apply RingOfIntegers.ext
    change quarticNormalizer (frobAtTop q (quarticNormalizer.symm (x : K))) =
      (frobAtTop q)⁻¹ (x : K)
    have h := normalizer_conjugates_galois (frobAtTop q) (quarticNormalizer.symm (x : K))
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  change (frobAtTop q)⁻¹ • x - x ^ Nat.card ((𝓞 M) ⧸ q'.asIdeal.under (𝓞 M))
    ∈ q.asIdeal.comap topNormalizerIntegers.symm.toRingHom
  let n := Nat.card ((𝓞 M) ⧸ q.asIdeal.under (𝓞 M))
  have hxpow : x ^ n = topNormalizerIntegers (topNormalizerIntegers.symm x ^ n) := by
    rw [map_pow, RingEquiv.apply_symm_apply]
  rw [hcard, ← hsmul, hxpow, ← map_sub, Ideal.mem_comap]
  change topNormalizerIntegers.symm (topNormalizerIntegers
    (frobAtTop q • topNormalizerIntegers.symm x - topNormalizerIntegers.symm x ^ n)) ∈ q.asIdeal
  rw [RingEquiv.symm_apply_apply]
  exact frobAtTop_spec q (topNormalizerIntegers.symm x)

theorem quarticArtinPrimeValue_inversion (p : HeightOneSpectrum (𝓞 M)) :
    quarticArtinPrimeValue (quarticPrimePermutation p) = (quarticArtinPrimeValue p)⁻¹ := by
  simp only [quarticArtinPrimeValue, quarticFrobenius_inversion, map_inv, Units.val_inv_eq_inv_val]


theorem quarticArtinPrimeValue_pow_four (p : HeightOneSpectrum (𝓞 M)) :
    quarticArtinPrimeValue p ^ 4 = 1 := by
  have hcard : Nat.card G = 4 :=
    (IsGaloisGroup.card_eq_finrank G M K).trans quarticBase_relDegree
  have hp : quarticFrobenius p ^ 4 = 1 := hcard ▸ pow_card_eq_one'
  let χ := (Units.coeHom ℂ).comp quarticGaloisCharacter
  change χ (quarticFrobenius p) ^ 4 = 1
  rw [← map_pow, hp, map_one]
end
end MO404462Q1
