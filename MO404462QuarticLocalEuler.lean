
import MO404462TowerEuler
/-! Local Euler-factor identity for the primitive characters of a cyclic
group of order four and their quadratic quotient. -/

namespace MO404462Q1

open NumberField IsDedekindDomain
open scoped NumberField

noncomputable section

private theorem square_eq_neg_one_of_sq_sq {w : ℂ} (h : w^2 = 1) (h₁ : w ≠ 1) : w = -1 := by
  have hp : (w - 1) * (w + 1) = 0 := by linear_combination h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h₁))

/-- The two primitive quartic local factors are the quotient of the
degree-four and degree-two local factors. This identity covers all three
possible orders of an unramified Frobenius element. -/
theorem quartic_localEulerFactor (χ z : ℂ) (hχ : χ^4 = 1) :
    let f := orderOf χ
    let d := orderOf (χ^2)
    ((1 - z^f)⁻¹)^(4/f) =
      ((1 - z^d)⁻¹)^(2/d) * ((1 - χ*z)⁻¹ * (1 - χ⁻¹*z)⁻¹) := by
  have hfdiv : orderOf χ ∣ 4 := orderOf_dvd_of_pow_eq_one hχ
  have hfpos : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hχ⟩)
  have hfle := Nat.le_of_dvd (by decide : 0 < 4) hfdiv
  have hf : orderOf χ = 1 ∨ orderOf χ = 2 ∨ orderOf χ = 4 := by
    interval_cases orderOf χ <;> simp_all
  intro f d
  have hbase : (1 - z^f)^(4/f) =
      (1 - z^d)^(2/d) * ((1 - χ*z) * (1 - χ⁻¹*z)) := by
    change (1 - z^(orderOf χ))^(4/orderOf χ) =
      (1 - z^(orderOf (χ^2)))^(2/orderOf (χ^2)) * ((1 - χ*z) * (1 - χ⁻¹*z))
    rcases hf with hf | hf | hf
    · have h : χ = 1 := orderOf_eq_one_iff.mp hf
      rw [h]
      norm_num [orderOf_one]
      ring
    · have hsq : χ^2 = 1 := hf ▸ pow_orderOf_eq_one χ
      have hn : χ ≠ 1 := by intro h; simp [h] at hf
      have hm := square_eq_neg_one_of_sq_sq hsq hn
      rw [hf, hsq, orderOf_one, hm]
      norm_num
      ring
    · have hsq : χ^2 = -1 := by
        apply square_eq_neg_one_of_sq_sq
        · simpa only [← pow_mul] using hχ
        · intro h
          have hv := orderOf_dvd_of_pow_eq_one h
          rw [hf] at hv
          norm_num at hv
      have hi : χ⁻¹ = -χ := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination -hsq
      let : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hd : orderOf (χ ^ 2) = 2 := by
        rw [hsq]
        exact orderOf_eq_prime (by norm_num) (by norm_num)
      rw [hf, hd, hi]
      norm_num
      linear_combination (z^2 - z^4) * hsq
  simpa only [mul_inv, inv_pow] using congrArg (fun w : ℂ => w⁻¹) hbase

end
end MO404462Q1
