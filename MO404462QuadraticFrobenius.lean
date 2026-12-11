
import MO404462QuadraticTower
import MO404462QuarticFrobenius

/-! Frobenius in the quadratic quotient of the cyclic quartic extension. -/

namespace MO404462Q1

open Polynomial OMA.S_mo_404462 NumberField IsDedekindDomain
open scoped NumberField

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

private abbrev K := AdjoinRoot definingPolynomial
private abbrev M := QuarticBase
private abbrev T := QuadraticFixedField
private abbrev G := K ≃ₐ[M] K
private abbrev H := Subgroup.zpowers quarticGenerator

private theorem square_eq_one_iff_mem_even {G' : Type*} [Group G'] [Finite G']
    {a x : G'} (ha : orderOf a = 4) (hx : x ∈ Subgroup.zpowers a) :
    x ^ 2 = 1 ↔ x ∈ Subgroup.zpowers (a ^ 2) := by
  constructor
  · obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hx)
    intro h
    rw [← pow_mul] at h
    have hdvd := orderOf_dvd_of_pow_eq_one h
    rw [ha] at hdvd
    obtain ⟨j, hj⟩ := hdvd
    have he : n = 2 * j := by omega
    rw [he, pow_mul]
    exact Subgroup.npow_mem_zpowers _ _
  · intro h
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr h)
    have h4 : (a ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 from rfl, ← ha, pow_orderOf_eq_one]
    rw [pow_right_comm, h4, one_pow]

private theorem restrict_eq_one_iff (g : G) :
    AlgEquiv.restrictNormalHom T g = 1 ↔ g^2 = 1 := by
  let e : H ≃* G := IntermediateField.subgroupEquivAlgEquiv H
  obtain ⟨t, rfl⟩ := e.surjective g
  have ht (x : K) : e t x = (t : K ≃ₐ[ℚ] K) x := rfl
  have hk : AlgEquiv.restrictNormalHom T (e t) = 1 ↔
      (t : K ≃ₐ[ℚ] K) ∈ T.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have he := AlgEquiv.restrictNormal_commutes (e t) T (⟨x, hx⟩ : T)
      change algebraMap T K ((AlgEquiv.restrictNormalHom T (e t)) ⟨x, hx⟩) = e t x at he
      rw [h, AlgEquiv.one_apply, ht] at he
      exact he.symm
    · intro h
      ext1 x
      apply (algebraMap T K).injective
      rw [AlgEquiv.one_apply]
      change algebraMap T K ((e t).restrictNormal T x) = algebraMap T K x
      rw [AlgEquiv.restrictNormal_commutes, ht]
      exact h x x.property
  rw [hk, show T.fixingSubgroup = Subgroup.zpowers (quarticGenerator^2) from
    IntermediateField.fixingSubgroup_fixedField _]
  rw [← square_eq_one_iff_mem_even quarticGenerator_order t.property]
  constructor
  · intro h
    rw [← map_pow, ← map_one e]
    exact congrArg e (Subtype.ext h)
  · intro h
    rw [← map_pow, ← map_one e] at h
    exact congrArg Subtype.val (e.injective h)

private theorem restrictFrobenius_spec (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 T)) (w : HeightOneSpectrum (𝓞 K))
    [hq : q.asIdeal.LiesOver p.asIdeal] [hw : w.asIdeal.LiesOver q.asIdeal] :
    IsArithFrobAt (𝓞 M) (AlgEquiv.restrictNormalHom T (quarticFrobenius p)) q.asIdeal := by
  have hwp : w.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans w.asIdeal q.asIdeal p.asIdeal
  have h := quarticFrobenius_spec p w hwp
  intro x
  apply (Ideal.mem_of_liesOver w.asIdeal q.asIdeal _).mpr
  change algebraMap (𝓞 T) (𝓞 K)
    ((AlgEquiv.restrictNormalHom T (quarticFrobenius p)) • x -
      x ^ Nat.card ((𝓞 M) ⧸ q.asIdeal.under (𝓞 M))) ∈ w.asIdeal
  rw [map_sub, map_pow]
  have hcomm : algebraMap (𝓞 T) (𝓞 K)
      ((AlgEquiv.restrictNormalHom T (quarticFrobenius p)) • x) =
      quarticFrobenius p • (algebraMap (𝓞 T) (𝓞 K) x) := by
    apply RingOfIntegers.ext
    exact AlgEquiv.restrictNormal_commutes (quarticFrobenius p) T (x : T)
  rw [hcomm, hq.over.symm, hwp.over]
  exact h (algebraMap (𝓞 T) (𝓞 K) x)

private theorem orderOf_restrict_eq_sq (p : HeightOneSpectrum (𝓞 M)) :
    orderOf (AlgEquiv.restrictNormalHom T (quarticFrobenius p)) =
      orderOf (quarticArtinPrimeValue p ^ 2) := by
  let g := quarticFrobenius p
  let χ := (Units.coeHom ℂ).comp quarticGaloisCharacter
  have hχ : Function.Injective χ :=
    Units.val_injective.comp quarticGaloisCharacter_injective
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  change (AlgEquiv.restrictNormalHom T g)^n = 1 ↔ (χ g ^ 2)^n = 1
  rw [← map_pow, restrict_eq_one_iff]
  have he : (χ g ^ 2)^n = χ ((g^n)^2) := by
    rw [map_pow, map_pow, pow_right_comm]
  rw [he, ← map_one χ, hχ.eq_iff]

/-- In the quadratic fixed field the residue degree is the order of
the square of the quartic Artin value. -/
theorem quadraticFixedField_inertiaDeg (p : HeightOneSpectrum (𝓞 M))
    (q : HeightOneSpectrum (𝓞 T)) (hq : q.asIdeal.LiesOver p.asIdeal) :
    q.asIdeal.inertiaDeg (𝓞 M) = orderOf (quarticArtinPrimeValue p ^ 2) := by
  obtain ⟨w⟩ := Ideal.nonempty_primesOver (R := 𝓞 T) (S := 𝓞 K) q.asIdeal
  let w₀ : HeightOneSpectrum (𝓞 K) :=
    ⟨w.1, w.2.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot w.2⟩
  let : w₀.asIdeal.LiesOver q.asIdeal := w.2.2
  let : q.asIdeal.LiesOver p.asIdeal := hq
  let : Algebra.IsUnramifiedAt (𝓞 M) q.asIdeal :=
    quadraticFixedField_isUnramifiedAt q.asIdeal
  exact (orderOf_arithFrobAt_of_unramified M T p q (restrictFrobenius_spec p q w₀)).symm.trans
    (orderOf_restrict_eq_sq p)

end
end MO404462Q1
