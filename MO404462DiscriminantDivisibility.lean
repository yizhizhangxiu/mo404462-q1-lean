import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Discriminant

/-! Divisibility of the discriminant by comparison with integral families. -/

open NumberField Matrix Module
open scoped NumberField

namespace MO404462Q1

/-- A full-size integral family has discriminant divisible by the field
discriminant. No integral basis of the field has to be computed. -/
theorem discr_integralFamily_eq_sq_mul {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : Module.finrank ℚ K = Fintype.card ι) (a : ι → 𝓞 K) :
    ∃ d : ℤ, Algebra.discr ℤ a = d ^ 2 * discr K := by
  classical
  let b₀ := RingOfIntegers.basis K
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b₀, RingOfIntegers.rank, hn]
  let e := Fintype.equivOfCardEq hc
  let b : Basis (ι) ℤ (𝓞 K) := b₀.reindex e
  let P : Matrix (ι) (ι) ℤ := fun i j => b.repr (a i) j
  have hb : Algebra.discr ℤ b = discr K := by
    change Algebra.discr ℤ (b₀.reindex e : ι → 𝓞 K) = discr K
    rw [Basis.coe_reindex, Algebra.discr_reindex]
  have ha : P.map (algebraMap ℤ (𝓞 K)) *ᵥ (b : ι → 𝓞 K) = a := by
    funext i
    change (∑ j, algebraMap ℤ (𝓞 K) (b.repr (a i) j) * b j) = a i
    simpa only [Algebra.smul_def] using b.sum_repr (a i)
  exact ⟨P.det, by rw [← ha, Algebra.discr_of_matrix_mulVec, hb]⟩

theorem discr_dvd_integralFamily {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (hn : Module.finrank ℚ K = n) (a : Fin n → 𝓞 K) :
    discr K ∣ Algebra.discr ℤ a := by
  obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (hn.trans (Fintype.card_fin n).symm) a
  rw [h]
  exact dvd_mul_left _ _

/-- Candidate discriminants of the three full-rank orders, computed by the
arithmetic verifier. The gcd check needs only exact integer arithmetic. -/
def primitiveOrderDiscriminant : ℤ :=
  3624673508632837516162691455850260708918897821765022355241723731659977430826640246543838473877146110070064111602553097032608992373742105836042992035241817580217129040277133249183330618482616608422913740378379074369855578271650859680396767851100818787443582058363451664944821460454507780303257255112170480307087366964918616064

def orderDiscriminantAtTwo : ℤ := 3^6 * 163^28

def orderDiscriminantAtThree : ℤ := 2^24 * 163^28

theorem gcd_order_discriminants :
    Int.gcd primitiveOrderDiscriminant (Int.gcd orderDiscriminantAtTwo orderDiscriminantAtThree) =
      163^16 := by decide +kernel

/-- It suffices to verify the three order discriminants to bound the field
discriminant. -/
theorem discr_bound_of_three_integralFamilies {K : Type*} [Field K] [NumberField K]
    (hn : Module.finrank ℚ K = 24) (a b c : Fin 24 → 𝓞 K)
    (ha : Algebra.discr ℤ a = primitiveOrderDiscriminant)
    (hb : Algebra.discr ℤ b = orderDiscriminantAtTwo)
    (hc : Algebra.discr ℤ c = orderDiscriminantAtThree) :
    (discr K).natAbs ≤ 163^16 := by
  have da := ha ▸ discr_dvd_integralFamily hn a
  have db := hb ▸ discr_dvd_integralFamily hn b
  have dc := hc ▸ discr_dvd_integralFamily hn c
  have hp := Int.dvd_coe_gcd da (Int.dvd_coe_gcd db dc)
  rw [gcd_order_discriminants] at hp
  exact Nat.le_of_dvd (by decide)
    (Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hp))

end MO404462Q1
