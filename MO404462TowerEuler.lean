
import MO404462QuarticProduct
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! Regroup the Euler product in a tower by primes of the base field. -/

namespace MO404462Q1

open NumberField IsDedekindDomain
open scoped NumberField BigOperators

noncomputable section

private def primeFiberEquiv (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) :
    {q : HeightOneSpectrum (𝓞 L) // q.under (𝓞 K) = p} ≃
      {Q : Ideal (𝓞 L) // Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L)} where
  toFun q := ⟨q.1.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).2
    ⟨q.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal q.2).symm⟩⟩⟩
  invFun Q := by
    have h := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).1 Q.2
    exact ⟨⟨Q.1, h.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot h⟩,
      HeightOneSpectrum.ext h.2.over.symm⟩
  left_inv q := Subtype.ext (HeightOneSpectrum.ext rfl)
  right_inv Q := Subtype.ext rfl

/-- The full local factor at a prime of the base, including every prime above it. -/
def towerEulerFactor (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L), (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹

theorem towerEulerFactor_hasProd_of_prime_product (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {s Z : ℂ}
    (hprime : HasProd (fun q : HeightOneSpectrum (𝓞 L) =>
      (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s))⁻¹) Z) :
    HasProd (fun p : HeightOneSpectrum (𝓞 K) => towerEulerFactor K L p s)
      Z := by
  classical
  let u : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K) :=
    HeightOneSpectrum.under (𝓞 K)
  have h := (Equiv.sigmaFiberEquiv u).hasProd_iff.mpr
    hprime
  refine h.sigma fun p => ?_
  let e := primeFiberEquiv K L p
  let := Fintype.ofEquiv _ e.symm
  change HasProd
    (fun q : {q : HeightOneSpectrum (𝓞 L) // u q = p} =>
      (1 - (Ideal.absNorm q.1.asIdeal : ℂ) ^ (-s))⁻¹)
    (towerEulerFactor K L p s)
  unfold towerEulerFactor
  rw [← Finset.prod_coe_sort, ← Fintype.prod_equiv e
    (fun q => (1 - (Ideal.absNorm q.1.asIdeal : ℂ) ^ (-s))⁻¹)
    (fun q => (1 - (Ideal.absNorm (q : Ideal (𝓞 L)) : ℂ) ^ (-s))⁻¹) (fun q => rfl)]
  exact hasProd_fintype _

/-- In an unramified Galois extension, the regrouped factor depends only on
the common residue degree and the degree of the extension. -/
theorem towerEulerFactor_unramified (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [Algebra.IsUnramifiedAt (𝓞 K) q.asIdeal] (s : ℂ) :
    towerEulerFactor K L p s =
      ((1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ q.asIdeal.inertiaDeg (𝓞 K))⁻¹) ^
        (Module.finrank K L / q.asIdeal.inertiaDeg (𝓞 K)) := by
  classical
  let P := p.asIdeal
  let Q := q.asIdeal
  let G := L ≃ₐ[K] L
  let f := Q.inertiaDeg (𝓞 K)
  have he := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 K) (p := Q)
  have hcount := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 L) G
  rw [← IsDedekindDomain.coe_primesOverFinset p.ne_bot (𝓞 L), Set.ncard_coe_finset,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q G, he, one_mul,
    Ideal.inertiaDegIn_eq_inertiaDeg P Q G,
    IsGaloisGroup.card_eq_finrank G K L] at hcount
  have hf : 0 < f := by
    by_contra! hn
    have hzero : f = 0 := Nat.eq_zero_of_le_zero hn
    rw [show Q.inertiaDeg (𝓞 K) = 0 from hzero, mul_zero] at hcount
    exact Module.finrank_pos.ne' hcount.symm
  have hfactors : ∀ W ∈ IsDedekindDomain.primesOverFinset P (𝓞 L),
      (1 - (Ideal.absNorm W : ℂ)^(-s))⁻¹ =
        (1 - ((Ideal.absNorm P : ℂ)^(-s))^f)⁻¹ := by
    intro W hw
    obtain ⟨hp, ho⟩ := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).mp hw
    let : W.IsPrime := hp
    let : W.LiesOver P := ho
    have hW := Ideal.inertiaDeg_eq_of_isGaloisGroup P W Q G
    have hN : ((Ideal.absNorm P : ℕ) : ℂ)^f = (Ideal.absNorm W : ℂ) := by
      rw [show f = W.inertiaDeg (𝓞 K) from hW.symm, ← Nat.cast_pow,
        Ideal.absNorm_pow_inertiaDeg (p := P) (q := W) (R := 𝓞 K) (S := 𝓞 L)]
    have hpow : ((Ideal.absNorm P : ℂ)^(-s))^f = (Ideal.absNorm W : ℂ)^(-s) := by
      rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, hN]
    rw [hpow]
  unfold towerEulerFactor
  rw [Finset.prod_congr rfl hfactors, Finset.prod_const, ← hcount, Nat.mul_div_cancel _ hf]

end
end MO404462Q1
