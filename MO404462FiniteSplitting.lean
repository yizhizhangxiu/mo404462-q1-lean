import MO404462Subfields
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite polynomial identities used in the proposed Frobenius calculation.

The identities are first proved over `ℤ[X]`, where `ring` can normalize all
coefficients.  We then map them to `ZMod 2` or `ZMod 3`; the error terms vanish
because the characteristic divides their scalar coefficients.  This avoids
relying on computational reduction of `ZMod` numerals (which is noncomputable
in the quotient presentation used by Mathlib).

Applying these identities to prime ideals of the target requires the corresponding local order to be maximal.
-/

open Polynomial

namespace Mo404462.FiniteSplitting

noncomputable def hInt : ℤ[X] :=
  X^8 + 9 * X^6 + 23 * X^4 + 14 * X^2 + 1

noncomputable def gInt : ℤ[X] :=
  X^8 - 4 * X^7 + 16 * X^6 - 34 * X^5 + 54 * X^4 -
    56 * X^3 + 36 * X^2 - 13 * X + 2

private noncomputable def hThreeRhsInt : ℤ[X] :=
  (X - 1) * (X + 1) *
    (X^3 - X^2 + X + 1) * (X^3 + X^2 + X - 1)

private noncomputable def gTwoRhsInt : ℤ[X] :=
  X * (X + 1) * (X^3 + X + 1) * (X^3 + X^2 + 1)

private noncomputable def hTwoRhsInt : ℤ[X] := X^8 + X^6 + X^4 + 1

private theorem h_int_three_identity :
    hInt = hThreeRhsInt + 9 * X^6 + 21 * X^4 + 18 * X^2 := by
  dsimp [hInt, hThreeRhsInt]
  ring

private theorem g_int_two_identity :
    gInt = gTwoRhsInt - 6 * X^7 + 14 * X^6 - 38 * X^5 +
      50 * X^4 - 58 * X^3 + 34 * X^2 - 14 * X + 2 := by
  dsimp [gInt, gTwoRhsInt]
  ring

private theorem h_int_two_identity :
    hInt = hTwoRhsInt + 8 * X^6 + 22 * X^4 + 14 * X^2 := by
  dsimp [hInt, hTwoRhsInt]
  ring

noncomputable def hMod2 : Polynomial (ZMod 2) :=
  Polynomial.map (Int.castRingHom (ZMod 2)) hInt

noncomputable def hMod3 : Polynomial (ZMod 3) :=
  Polynomial.map (Int.castRingHom (ZMod 3)) hInt

noncomputable def gMod2 : Polynomial (ZMod 2) :=
  Polynomial.map (Int.castRingHom (ZMod 2)) gInt

private theorem cast9_mod3 : (9 : ZMod 3) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 9 0 3).2 (by norm_num)

private theorem cast21_mod3 : (21 : ZMod 3) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 21 0 3).2 (by norm_num)

private theorem cast18_mod3 : (18 : ZMod 3) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 18 0 3).2 (by norm_num)

private theorem cast6_mod2 : (6 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 6 0 2).2 (by norm_num)

private theorem cast14_mod2 : (14 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 14 0 2).2 (by norm_num)

private theorem cast38_mod2 : (38 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 38 0 2).2 (by norm_num)

private theorem cast50_mod2 : (50 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 50 0 2).2 (by norm_num)

private theorem cast58_mod2 : (58 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 58 0 2).2 (by norm_num)

private theorem cast34_mod2 : (34 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 34 0 2).2 (by norm_num)

private theorem cast8_mod2 : (8 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 8 0 2).2 (by norm_num)

private theorem cast22_mod2 : (22 : ZMod 2) = 0 := by
  exact (ZMod.intCast_eq_intCast_iff' 22 0 2).2 (by norm_num)

private theorem cast2_mod2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2

/-- A natural-number coefficient that vanishes in `R` also vanishes as a
polynomial constant.  Writing this lemma at the polynomial level is important:
` simp` does not automatically expose an `OfNat` polynomial as `C n`. -/
private theorem polynomial_natCast_eq_zero {R : Type*} [Semiring R]
    (n : ℕ) (hn : (n : R) = 0) : (n : Polynomial R) = 0 := by
  rw [show (n : Polynomial R) = Polynomial.C (n : R) by
    simp]
  simp [hn]

theorem h_mod_three_factorization :
    hMod3 = (X - 1) * (X + 1) *
      (X^3 - X^2 + X + 1) * (X^3 + X^2 + X - 1) := by
  change Polynomial.map (Int.castRingHom (ZMod 3)) hInt = _
  rw [h_int_three_identity]
  have h9 : (9 : Polynomial (ZMod 3)) = 0 :=
    polynomial_natCast_eq_zero 9 cast9_mod3
  have h21 : (21 : Polynomial (ZMod 3)) = 0 :=
    polynomial_natCast_eq_zero 21 cast21_mod3
  have h18 : (18 : Polynomial (ZMod 3)) = 0 :=
    polynomial_natCast_eq_zero 18 cast18_mod3
  simp [hThreeRhsInt, h9, h21, h18]

theorem g_mod_two_factorization :
    gMod2 = X * (X + 1) * (X^3 + X + 1) * (X^3 + X^2 + 1) := by
  change Polynomial.map (Int.castRingHom (ZMod 2)) gInt = _
  rw [g_int_two_identity]
  have h6 : (6 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 6 cast6_mod2
  have h14 : (14 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 14 cast14_mod2
  have h38 : (38 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 38 cast38_mod2
  have h50 : (50 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 50 cast50_mod2
  have h58 : (58 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 58 cast58_mod2
  have h34 : (34 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 34 cast34_mod2
  have h2 : (2 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 2 cast2_mod2
  simp [gTwoRhsInt, h6, h14, h38, 
    h50, h58, h34, h2]

/-- The reduction of the octic polynomial modulo 2 is not used directly,
    because the index of its power basis is divisible by 2. -/
theorem h_mod_two_reduction :
    hMod2 = X^8 + X^6 + X^4 + 1 := by
  change Polynomial.map (Int.castRingHom (ZMod 2)) hInt = _
  rw [h_int_two_identity]
  have h8 : (8 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 8 cast8_mod2
  have h22 : (22 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 22 cast22_mod2
  have h14 : (14 : Polynomial (ZMod 2)) = 0 :=
    polynomial_natCast_eq_zero 14 cast14_mod2
  simp [hTwoRhsInt, h8, h22, h14]

/-- The cubic subfield stays inert in the modular calculation at 3. -/
theorem c_mod_three_irreducible : Irreducible (MO404462Q1.cubic : (ZMod 3)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (MO404462Q1.cubic : (ZMod 3)[X]).natDegree = 3 := by
      unfold MO404462Q1.cubic
      compute_degree!
    simp [hd]
  · intro x
    unfold IsRoot MO404462Q1.cubic
    rw [eval_sub, eval_sub, eval_sub, eval_mul, eval_mul, eval_pow, eval_pow, eval_X,
      eval_one, eval_ofNat, eval_ofNat]
    fin_cases x <;> decide

theorem gMod2_dvd_X_pow_sub_X : gMod2 ∣ X ^ 8 - X := by
  have h : gTwoRhsInt = X ^ 8 - X + 2 * (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 +
      X ^ 3 + X ^ 2 + X) := by
    unfold gTwoRhsInt
    ring
  have hz : (2 : (ZMod 2)[X]) = 0 := polynomial_natCast_eq_zero 2 cast2_mod2
  have he := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) h
  simp [gTwoRhsInt, hz] at he
  rw [g_mod_two_factorization, he]

theorem hMod3_dvd_X_pow_sub_X : hMod3 ∣ X ^ 27 - X := by
  let q : ℤ[X] := X^19 + X^15 + X^13 + 2*X^9 + X^5 + 2*X^3 + 2*X
  have h : hThreeRhsInt * q = X ^ 27 - X + 3 * (X ^ 23 - X ^ 21 + X ^ 19 -
      X ^ 15 + 2 * X ^ 13 - 2 * X ^ 11 + 2 * X ^ 9 - X ^ 5 - 2 * X ^ 3 + X) := by
    unfold hThreeRhsInt q
    ring
  have hz : (3 : (ZMod 3)[X]) = 0 := polynomial_natCast_eq_zero 3 (ZMod.natCast_self 3)
  have he := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) h
  simp [hThreeRhsInt, hz] at he
  rw [h_mod_three_factorization]
  exact ⟨_, he.symm⟩

end Mo404462.FiniteSplitting
