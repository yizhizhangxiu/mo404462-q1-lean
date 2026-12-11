import MO404462Target
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Read the prime-ideal norms used by the certificate from a residue algebra. -/

open IsDedekindDomain
open scoped NumberField

namespace MO404462Q1

noncomputable section

theorem idealAbsNorm_eq_natCard {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    Ideal.absNorm I = Nat.card (𝓞 K ⧸ I) := by
  let : Infinite (𝓞 K) := Infinite.of_injective (algebraMap ℤ (𝓞 K))
    (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  exact (Ideal.absNorm_apply I).trans (Submodule.cardQuot_apply I)

/-- A product description of the reduction of the integer ring gives eight
distinct prime ideals, each with the order of one residue field as its norm. -/
theorem factorization_of_residue_product {K F : Type*} [Field K] [NumberField K] [Field F]
    (p : ℕ) (hp : p ≠ 0)
    (e : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → F)) :
    ∃ P : Fin 8 ↪ HeightOneSpectrum (𝓞 K),
      (∀ i, Ideal.absNorm (P i).asIdeal = Nat.card F) ∧
      (∏ i, (P i).asIdeal) = Ideal.span {(p : 𝓞 K)} := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let q : 𝓞 K →+* (Fin 8 → F) := e.toRingHom.comp (Ideal.Quotient.mk I)
  have hq : Function.Surjective q := e.surjective.comp Ideal.Quotient.mk_surjective
  let f (i : Fin 8) : 𝓞 K →+* F := (Pi.evalRingHom (fun _ : Fin 8 => F) i).comp q
  have hf (i : Fin 8) : Function.Surjective (f i) := by
    intro x
    obtain ⟨a, ha⟩ := hq (fun _ => x)
    exact ⟨a, congrFun ha i⟩
  have hp' : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmem (i : Fin 8) : (p : 𝓞 K) ∈ RingHom.ker (f i) := by
    have he : Ideal.Quotient.mk I (p : 𝓞 K) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    change ((Pi.evalRingHom (fun _ : Fin 8 => F) i).comp e.toRingHom)
      (Ideal.Quotient.mk I ↑p) = 0
    rw [he, map_zero]
  let P (i : Fin 8) : HeightOneSpectrum (𝓞 K) :=
    ⟨RingHom.ker (f i), RingHom.ker_isPrime (f i), by
      intro h
      exact hp' (by simpa only [h, Ideal.mem_bot] using hmem i)⟩
  have hi : Function.Injective P := by
    intro i j heq
    by_contra hne
    obtain ⟨a, ha⟩ := hq (fun k => if k = i then 0 else 1)
    have hai : f i a = 0 := by
      change q a i = 0
      simpa using congrFun ha i
    have haj : f j a = 1 := by
      change q a j = 1
      simpa [Ne.symm hne] using congrFun ha j
    have haP : a ∈ (P i).asIdeal := hai
    rw [heq] at haP
    exact one_ne_zero (haj.symm.trans haP)
  have hfactor : (∏ i, (P i).asIdeal) = I := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · ext a
      simp only [Ideal.mem_iInf, Finset.mem_univ, forall_const]
      change (∀ i, f i a = 0) ↔ a ∈ I
      have hzero : (∀ i, f i a = 0) ↔ q a = 0 :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      rw [hzero]
      change e (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
      rw [← e.map_zero, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    · intro i _ j _ hij
      have hk : (P i).asIdeal ≠ (P j).asIdeal := by
        intro h
        apply hij
        apply hi
        exact HeightOneSpectrum.ext h
      apply Ideal.isCoprime_iff_sup_eq.mpr
      exact (RingHom.ker_isMaximal_of_surjective _ (hf i)).coprime_of_ne
        (RingHom.ker_isMaximal_of_surjective _ (hf j)) hk
  refine ⟨⟨P, hi⟩, ?_, hfactor⟩
  intro i
  rw [idealAbsNorm_eq_natCard]
  exact Nat.card_congr ((f i).quotientKerEquivOfSurjective (hf i)).toEquiv

theorem eight_of_residue_product {K F : Type*} [Field K] [NumberField K] [Field F]
    (p : ℕ) (hp : p ≠ 0)
    (e : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → F)) :
    ∃ P : Fin 8 ↪ HeightOneSpectrum (𝓞 K), ∀ i, Ideal.absNorm (P i).asIdeal = Nat.card F := by
  obtain ⟨P, hP, _⟩ := factorization_of_residue_product p hp e
  exact ⟨P, hP⟩

end
end MO404462Q1
