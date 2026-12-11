import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.SetTheory.Cardinal.Finite

/-! Construct the product of residue fields from a squarefree split polynomial. -/

open Polynomial

namespace MO404462Q1

noncomputable section

/-- Evaluation at the distinct roots of a split monic polynomial identifies
its quotient with a product of copies of the base field. -/
def adjoinRootProductOfSplits {F : Type*} [Field F] [Finite F]
    {q : F[X]} (hm : q.Monic) (hs : q.Splits) (hsep : q.Separable)
    {n : ℕ} (hn : q.natDegree = n) :
    AdjoinRoot q ≃+* (Fin n → F) := by
  classical
  have hr : Fintype.card (q.rootSet F) = n := by
    rw [card_rootSet_eq_natDegree hsep (by simpa using hs), hn]
  let e : Fin n ≃ q.rootSet F := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hr.symm)
  let v (i : Fin n) : F := (e i).val
  have hv : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let g (i : Fin n) : AdjoinRoot q →+* F :=
    AdjoinRoot.lift (RingHom.id F) (v i) (by
      rw [eval₂_id]
      exact (hm.mem_rootSet.mp (e i).property))
  let ev : AdjoinRoot q →+* (Fin n → F) := {
    toFun := fun x i => g i x
    map_one' := funext fun i => (g i).map_one
    map_zero' := funext fun i => (g i).map_zero
    map_mul' := fun x y => funext fun i => (g i).map_mul x y
    map_add' := fun x y => funext fun i => (g i).map_add x y }
  have he : Function.Surjective ev := by
    intro r
    refine ⟨AdjoinRoot.mk q (Lagrange.interpolate Finset.univ v r), funext fun i => ?_⟩
    change g i (AdjoinRoot.mk q (Lagrange.interpolate Finset.univ v r)) = r i
    simp only [g, AdjoinRoot.lift_mk, eval₂_id]
    exact Lagrange.eval_interpolate_at_node r hv.injOn (Finset.mem_univ i)
  have hc : Nat.card (AdjoinRoot q) = Nat.card (Fin n → F) := by
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv, hn]
  let : Finite (AdjoinRoot q) := Finite.of_injective _ (AdjoinRoot.powerBasisAux' hm).equivFun.injective
  exact RingEquiv.ofBijective ev ((Nat.bijective_iff_surjective_and_card ev).2 ⟨he, hc⟩)

/-- A divisor of Frobenius minus the identity splits into distinct linear
factors over the finite field. -/
def adjoinRootProductOfFiniteField {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [CharP F p] {q : (ZMod p)[X]} (hm : q.Monic)
    {n : ℕ} (hn : q.natDegree = n) (hcard : p ∣ Fintype.card F)
    (hd : q ∣ X ^ Fintype.card F - X) :
    AdjoinRoot (q.map (algebraMap (ZMod p) F)) ≃+* (Fin n → F) := by
  have hd' : q.map (algebraMap (ZMod p) F) ∣ (X ^ Fintype.card F - X : F[X]) := by
    simpa using (map_dvd (algebraMap (ZMod p) F) hd)
  have ht : (X ^ Fintype.card F - X : F[X]).Separable :=
    galois_poly_separable p _ hcard
  have hs : (X ^ Fintype.card F - X : F[X]).Splits := by
    simpa using (FiniteField.splits_X_pow_card_sub_X p (K := F))
  exact adjoinRootProductOfSplits (hm.map _) (hs.of_dvd ht.ne_zero hd') (ht.of_dvd hd')
    ((hm.natDegree_map _).trans hn)

end

end MO404462Q1
