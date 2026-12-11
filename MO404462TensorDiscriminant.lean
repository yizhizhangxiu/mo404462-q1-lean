import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The discriminant of a product basis is the determinant of the
Kronecker product of the two trace matrices. -/

namespace MO404462Q1

open Algebra TensorProduct Matrix
open scoped TensorProduct Kronecker

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

theorem trace_tmul [Module.Free R A] [Module.Free R B] [Module.Finite R A]
    [Module.Finite R B] (x : A) (y : B) :
    Algebra.trace R (A ⊗[R] B) (x ⊗ₜ y) = Algebra.trace R A x * Algebra.trace R B y := by
  rw [Algebra.trace_apply, Algebra.trace_apply, Algebra.trace_apply]
  have hh : Algebra.lmul R (A ⊗[R] B) (x ⊗ₜ y) =
      TensorProduct.map (Algebra.lmul R A x) (Algebra.lmul R B y) := by
    ext a b
    simp [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hh, LinearMap.trace_tensorProduct']

theorem discr_tensorProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (a : Module.Basis ι R A) (b : Module.Basis κ R B) :
    Algebra.discr R (a.tensorProduct b) =
      Algebra.discr R a ^ Fintype.card κ * Algebra.discr R b ^ Fintype.card ι := by
  let : Module.Free R A := Module.Free.of_basis a
  let : Module.Free R B := Module.Free.of_basis b
  let : Module.Finite R A := Module.Finite.of_basis a
  let : Module.Finite R B := Module.Finite.of_basis b
  have he : Algebra.traceMatrix R (a.tensorProduct b) =
      Algebra.traceMatrix R a ⊗ₖ Algebra.traceMatrix R b := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.TensorProduct.tmul_mul_tmul, trace_tmul]
  rw [Algebra.discr_def, he, det_kronecker, ← Algebra.discr_def, ← Algebra.discr_def]

end MO404462Q1
