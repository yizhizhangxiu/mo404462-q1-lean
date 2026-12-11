import MO404462ResidueProduct
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-! Passing the reduction of an integral order to the ring of integers. -/

open scoped NumberField

namespace MO404462Q1

noncomputable section

/-- If the reduction of an order is reduced, lying over makes its map to the
integer-ring quotient injective. This uses no index computation. -/
theorem injective_reduction_of_integral {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]
    (hAB : Function.Injective (algebraMap A B)) (I : Ideal A) (J : Ideal B)
    (hI : I.IsRadical) (hJ : I.map (algebraMap A B) = J) :
    Function.Injective
      (Ideal.quotientMap J (algebraMap A B)
        (Ideal.map_le_iff_le_comap.mp hJ.le) : A ⧸ I →+* B ⧸ J) := by
  apply (RingHom.injective_iff_ker_eq_bot _).2
  apply le_antisymm ?_ bot_le
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  intro hx
  rw [RingHom.mem_ker, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hI.radical, Ideal.radical_eq_sInf,
    Ideal.mem_sInf]
  intro P hP
  let : P.IsPrime := hP.2
  have hk : RingHom.ker (algebraMap A B) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).1 hAB
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P (by rw [hk]; exact bot_le)
  have hI' : I ≤ Q.comap (algebraMap A B) := by
    change I ≤ Q.under A
    simpa only [hQ] using hP.1
  rw [← hJ] at hx
  have hq := Ideal.map_le_iff_le_comap.mpr hI' hx
  have : x ∈ Q.under A := hq
  simpa only [hQ] using this

/-- A product of fields of the expected cardinality in an integral order
already gives that product description for the ring of integers. -/
def residueProductOfOrder {A K F : Type*} [CommRing A] [Field K] [NumberField K] [Field F]
    (f : A →+* 𝓞 K) (hf : Function.Injective f) (p : ℕ) (hp : 0 < p)
    (e : (A ⧸ Ideal.span {(p : A)}) ≃+* (Fin 8 → F))
    (hcard : Nat.card F = p ^ 3) (hK : Module.finrank ℚ K = 24) :
    (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → F) := by
  letI : Algebra A (𝓞 K) := f.toAlgebra
  let : IsScalarTower ℤ A (𝓞 K) := IsScalarTower.of_algebraMap_eq (by
    intro z
    change (z : 𝓞 K) = f (z : A)
    simp)
  let : Algebra.IsIntegral A (𝓞 K) :=
    ⟨fun x => IsIntegral.tower_top (A := A) (x.isIntegral : IsIntegral ℤ x)⟩
  let I : Ideal A := Ideal.span {(p : A)}
  have hI : I.IsRadical := by
    intro x hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    have hpow : (e (Ideal.Quotient.mk I x)) ^ n = 0 := by
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn, map_zero]
    have heq : e (Ideal.Quotient.mk I x) = 0 := by
      ext i
      by_contra hne
      exact (pow_ne_zero n hne) (congrFun hpow i)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (heq.trans e.map_zero.symm))
  let J : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hJ : I.map (algebraMap A (𝓞 K)) = J := by
    simp [I, J, Ideal.map_span, Set.image_singleton]
  have hle : I ≤ J.comap f := by
    apply Ideal.map_le_iff_le_comap.mp
    exact hJ.le
  let g : A ⧸ I →+* 𝓞 K ⧸ J := Ideal.quotientMap J f hle
  have hg : Function.Injective g := injective_reduction_of_integral hf I J hI hJ
  have hJcard : Nat.card (𝓞 K ⧸ J) = p ^ 24 := by
    let : Infinite (𝓞 K) := Infinite.of_injective (algebraMap ℤ (𝓞 K))
      (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
    rw [← idealAbsNorm_eq_natCard, show J = Ideal.span {(p : 𝓞 K)} from rfl,
      Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hK]
  have hIfin : Finite (𝓞 K ⧸ J) := Nat.finite_of_card_ne_zero
    (by rw [hJcard]; exact pow_ne_zero _ hp.ne')
  have hIcard : Nat.card (A ⧸ I) = p ^ 24 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, hcard]
    norm_num [← pow_mul]
  have hb : Function.Bijective g :=
    (Nat.bijective_iff_injective_and_card g).2 ⟨hg, hIcard.trans hJcard.symm⟩
  exact (RingEquiv.ofBijective g hb).symm.trans e

end

end MO404462Q1
