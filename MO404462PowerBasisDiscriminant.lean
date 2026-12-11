import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! Relate the polynomial resultant to the integral trace form. -/

namespace MO404462Q1

open Polynomial NumberField Algebra
open scoped NumberField nonZeroDivisors

noncomputable section

theorem resultant_eq_norm_aeval {F K : Type*} [Field F] [Field K] [CharZero F]
    [Algebra F K] (pb : PowerBasis F K) (g : F[X]) :
    (minpoly F pb.gen).resultant g = Algebra.norm F (aeval pb.gen g) := by
  classical
  let : FiniteDimensional F K := pb.finite
  let p := minpoly F pb.gen
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  have hd (q : F[X]) : (q.map φ).natDegree = q.natDegree := natDegree_map _
  have hm : (p.map φ).Monic := (minpoly.monic pb.isIntegral_gen).map _
  change p.resultant g = _
  apply φ.injective
  rw [← resultant_map_map, ← hd p, ← hd g,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), hm.leadingCoeff, one_pow, one_mul]
  change _ = algebraMap F E (Algebra.norm F (aeval pb.gen g))
  rw [norm_eq_prod_embeddings F E]
  let e := PowerBasis.liftEquiv' pb (B := E)
  have hn : (p.aroots E).Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  rw [Fintype.prod_equiv e (fun σ : K →ₐ[F] E => σ (aeval pb.gen g))
    (fun x => (g.map φ).eval x.val)]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hn]
    intro x
    rfl
  · intro σ
    rw [PowerBasis.liftEquiv'_apply_coe]
    simpa only [φ, eval_map_algebraMap] using (aeval_algHom_apply σ pb.gen g).symm

theorem discr_powerBasis_eq_polynomial_discr {F K : Type*} [Field F] [Field K] [CharZero F]
    [Algebra F K] (pb : PowerBasis F K) :
    Algebra.discr F pb.basis = (minpoly F pb.gen).discr := by
  let : FiniteDimensional F K := pb.finite
  let p := minpoly F pb.gen
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hp : 0 < p.degree := (minpoly.irreducible pb.isIntegral_gen).degree_pos
  rw [Algebra.discr_powerBasis_eq_norm, ← resultant_eq_norm_aeval pb,
    natDegree_derivative, resultant_deriv hp, hm.leadingCoeff, mul_one, pb.finrank, ← pb.natDegree_minpoly]
  change (-1 : F) ^ (p.natDegree * (p.natDegree - 1) / 2) *
      ((-1 : F) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.discr) = p.discr
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem intCast_discr_integralFamily {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → 𝓞 K) :
    (Algebra.discr ℤ v : ℚ) =
      Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (v i)) := by
  classical
  have ht : (Algebra.traceMatrix ℤ v).map (algebraMap ℤ ℚ) =
      Algebra.traceMatrix ℚ (fun i => algebraMap (𝓞 K) K (v i)) := by
    ext i j
    simp only [Matrix.map_apply, traceMatrix_apply, traceForm_apply, ← map_mul]
    exact (Algebra.trace_localization ℤ ℤ⁰ (v i * v j)).symm
  rw [Algebra.discr_def, Algebra.discr_def, ← ht]
  exact RingHom.map_det (algebraMap ℤ ℚ) _

end
end MO404462Q1
