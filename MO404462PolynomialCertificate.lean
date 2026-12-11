import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Rational polynomial identities checked by reduction of coefficient lists.
The soundness argument uses only that the modulus vanishes at the evaluation point. -/

namespace MO404462Q1.PolynomialCertificate

open Polynomial

noncomputable def polynomial : List ℚ → ℚ[X]
  | [] => 0
  | a :: as => C a + X * polynomial as

def add : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: add as bs

def scale (c : ℚ) (as : List ℚ) : List ℚ := as.map (c * ·)

def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, bs => add (scale a bs) (0 :: mul as bs)

def trim : List ℚ → List ℚ
  | [] => []
  | a :: as =>
    let tail := trim as
    if a = 0 ∧ tail = [] then [] else a :: tail

def reduceStep (m : List ℚ) (n : ℕ) : ℕ → List ℚ → List ℚ
  | 0, v => trim v
  | d + 1, v =>
    let c := v[d + n]?.getD 0
    reduceStep m n d (add v (List.replicate d 0 ++ scale (-c) m))

def reduce (m v : List ℚ) : List ℚ :=
  reduceStep m (m.length - 1) (v.length + 1 - m.length) v

def composeMod (m f x : List ℚ) : List ℚ :=
  f.foldr (fun a acc => reduce m (add [a] (mul x acc))) []

theorem polynomial_add (v w : List ℚ) : polynomial (add v w) = polynomial v + polynomial w := by
  induction v generalizing w with
  | nil => simp [add, polynomial]
  | cons a as ih =>
    cases w with
    | nil => simp [add, polynomial]
    | cons b bs => simp only [add, polynomial, map_add, ih]; ring

theorem polynomial_scale (a : ℚ) (v : List ℚ) :
    polynomial (scale a v) = C a * polynomial v := by
  induction v with
  | nil => simp [scale, polynomial]
  | cons b bs ih =>
    change C (a * b) + X * polynomial (scale a bs) = _
    rw [ih, map_mul]
    simp only [polynomial]
    ring

theorem polynomial_mul (v w : List ℚ) : polynomial (mul v w) = polynomial v * polynomial w := by
  induction v with
  | nil => simp [mul, polynomial]
  | cons a as ih => simp only [mul, polynomial_add, polynomial_scale, polynomial,
      map_zero, zero_add, ih]; ring

theorem polynomial_trim (v : List ℚ) : polynomial (trim v) = polynomial v := by
  induction v with
  | nil => rfl
  | cons a as ih =>
    simp only [trim]
    split
    · rename_i h
      rw [h.1, polynomial, polynomial, map_zero, zero_add, ← ih, h.2, polynomial, mul_zero]
    · rw [polynomial, polynomial, ih]

theorem polynomial_shift (n : ℕ) (v : List ℚ) :
    polynomial (List.replicate n 0 ++ v) = X ^ n * polynomial v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, polynomial, ih, pow_succ', mul_assoc]

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem aeval_reduceStep {m : List ℚ} {x : A} (hm : aeval x (polynomial m) = 0)
    (n d : ℕ) (v : List ℚ) :
    aeval x (polynomial (reduceStep m n d v)) = aeval x (polynomial v) := by
  induction d generalizing v with
  | zero => simp only [reduceStep, polynomial_trim]
  | succ d ih =>
    simp only [reduceStep, ih, polynomial_add, polynomial_shift, polynomial_scale,
      map_add, map_mul, hm, mul_zero, add_zero]

theorem aeval_composeMod {m : List ℚ} {x : A} (hm : aeval x (polynomial m) = 0)
    (f v : List ℚ) :
    aeval x (polynomial (composeMod m f v)) = aeval (aeval x (polynomial v)) (polynomial f) := by
  induction f with
  | nil => simp [composeMod, polynomial]
  | cons a as ih =>
    change aeval x (polynomial (reduce m (add [a] (mul v (composeMod m as v))))) = _
    simp only [reduce, aeval_reduceStep hm, polynomial, polynomial_add, polynomial_mul,
      map_add, map_mul, mul_zero, add_zero, aeval_C, aeval_X, ih]

theorem zero_of_composeMod {m f v : List ℚ} (h : composeMod m f v = []) {x : A}
    (hm : aeval x (polynomial m) = 0) :
    aeval (aeval x (polynomial v)) (polynomial f) = 0 := by
  rw [← aeval_composeMod hm, h, polynomial, map_zero]

end MO404462Q1.PolynomialCertificate
