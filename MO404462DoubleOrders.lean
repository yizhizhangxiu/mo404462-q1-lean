import MO404462MonicOrders
import MO404462OrderReduction
import Mathlib.RingTheory.Ideal.Int

/-! Two-generator integral orders and their reductions. -/

open Polynomial NumberField
open scoped NumberField

namespace MO404462Q1

noncomputable section

abbrev DoubleOrder (c g : ℤ[X]) := AdjoinRoot (g.map (AdjoinRoot.of c))

/-- Reduction of a monogenic algebra commutes with reduction of its
coefficient ring. -/
def adjoinRootReduction {A B : Type*} [CommRing A] [CommRing B] (p : ℕ)
    (e : (A ⧸ Ideal.span {(p : A)}) ≃+* B) (h : A[X]) :
    (AdjoinRoot h ⧸ Ideal.span {(p : AdjoinRoot h)}) ≃+*
      AdjoinRoot (h.map (e.toRingHom.comp (Ideal.Quotient.mk _))) := by
  let I : Ideal A := Ideal.span {(p : A)}
  have hi : Ideal.span {(p : AdjoinRoot h)} = I.map (AdjoinRoot.of h) := by
    simp [I, Ideal.map_span, Set.image_singleton]
  refine (Ideal.quotEquivOfEq hi).trans ((AdjoinRoot.quotEquivQuotMap h I).toRingEquiv.trans ?_)
  exact AdjoinRoot.mapRingEquiv e _ _ (by rw [Polynomial.map_map]; exact Associated.refl _)

/-- Reduce the two monic relations before taking the iterated quotient. -/
def doubleOrderReduction (c g : ℤ[X]) (p : ℕ) :
    (DoubleOrder c g ⧸ Ideal.span {(p : DoubleOrder c g)}) ≃+*
      AdjoinRoot ((g.map (Int.castRingHom (ZMod p))).map
        (AdjoinRoot.of (c.map (Int.castRingHom (ZMod p))))) := by
  have hc : c.map ((Int.quotientSpanNatEquivZMod p).toRingHom.comp (Ideal.Quotient.mk _)) =
      c.map (Int.castRingHom (ZMod p)) := by congr 1
  let e : (AdjoinRoot c ⧸ Ideal.span {(p : AdjoinRoot c)}) ≃+*
      AdjoinRoot (c.map (Int.castRingHom (ZMod p))) :=
    hc ▸ adjoinRootReduction p (Int.quotientSpanNatEquivZMod p) c
  let u := adjoinRootReduction p e (g.map (AdjoinRoot.of c))
  have hu : (g.map (AdjoinRoot.of c)).map (e.toRingHom.comp (Ideal.Quotient.mk _)) =
      (g.map (Int.castRingHom (ZMod p))).map
        (AdjoinRoot.of (c.map (Int.castRingHom (ZMod p)))) := by
    simp only [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  exact hu ▸ u

/-- A root of a monic integral polynomial in the field determines a root in
the ring of integers. -/
theorem integral_root_of_rat_root {K : Type*} [Field K] [NumberField K] {f : ℤ[X]}
    (hm : f.Monic) {x : K} (hx : aeval x (f.map (Int.castRingHom ℚ)) = 0) :
    ∃ a : 𝓞 K, aeval a f = 0 := by
  have hx' : aeval x f = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    exact hx
  let a : 𝓞 K := ⟨x, ⟨f, hm, hx'⟩⟩
  refine ⟨a, ?_⟩
  apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hx'

/-- Adjoining integral roots of the two polynomials embeds the double order
when their rational degrees are coprime. -/
def doubleOrderEmbedding {K : Type*} [Field K] [NumberField K]
    {c g : ℤ[X]} (hc : c.Monic) (hg : g.Monic)
    (hcI : Irreducible (c.map (Int.castRingHom ℚ)))
    (hgI : Irreducible (g.map (Int.castRingHom ℚ)))
    (hcop : Nat.Coprime g.natDegree c.natDegree)
    (a b : 𝓞 K) (ha : aeval a c = 0) (hb : aeval b g = 0) :
    {f : DoubleOrder c g →+* 𝓞 K // Function.Injective f} := by
  let C := AdjoinRoot c
  let d := g.map (AdjoinRoot.of c)
  let f₀ : C →+* 𝓞 K := AdjoinRoot.lift (Int.castRingHom (𝓞 K)) a ha
  have h₀comp : f₀.comp (AdjoinRoot.of c) = Int.castRingHom (𝓞 K) := RingHom.ext_int _ _
  have heval : d.eval₂ f₀ b = 0 := by
    rw [eval₂_map, h₀comp]
    exact hb
  let f : AdjoinRoot d →+* 𝓞 K := AdjoinRoot.lift f₀ b heval
  let cQ := c.map (Int.castRingHom ℚ)
  let : Fact (Irreducible cQ) := ⟨hcI⟩
  let CQ := AdjoinRoot cQ
  let i₀ : C →+* CQ := AdjoinRoot.map (Int.castRingHom ℚ) c cQ dvd_rfl
  have hi₀ : Function.Injective i₀ :=
    adjoinRoot_map_injective _ (Int.cast_injective) hc
  let dQ := d.map i₀
  let i : AdjoinRoot d →+* AdjoinRoot dQ := AdjoinRoot.map i₀ d dQ dvd_rfl
  have hi : Function.Injective i := adjoinRoot_map_injective i₀ hi₀ (hg.map _)
  have hk : dQ = (g.map (Int.castRingHom ℚ)).map (algebraMap ℚ CQ) := by
    simp only [dQ, d, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hdeg : Module.finrank ℚ CQ = c.natDegree :=
    finrank_quotient_span_eq_natDegree.trans (hc.natDegree_map _)
  have hdQ : Irreducible dQ := by
    rw [hk]
    apply irreducible_map_rat_of_coprime hgI
    rwa [hg.natDegree_map, hdeg]
  let : Fact (Irreducible dQ) := ⟨hdQ⟩
  let ι : 𝓞 K →+* K := algebraMap (𝓞 K) K
  have hca : aeval (ι a) cQ = 0 := by
    change aeval (algebraMap (𝓞 K) K a) (c.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap ℚ (algebraMap (𝓞 K) K a) c]
    have h := aeval_algebraMap_apply K a c
    rw [h, ha, map_zero]
  let j₀ : CQ →+* K := AdjoinRoot.lift (algebraMap ℚ K) (ι a) hca
  have hj₀ : j₀.comp i₀ = ι.comp f₀ := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext_int _ _
    · change j₀ (i₀ (AdjoinRoot.root c)) = ι (f₀ (AdjoinRoot.root c))
      have hmap : i₀ (AdjoinRoot.root c) = AdjoinRoot.root cQ := AdjoinRoot.map_root ..
      have hjr : j₀ (AdjoinRoot.root cQ) = ι a := AdjoinRoot.lift_root hca
      have hfr : f₀ (AdjoinRoot.root c) = a := AdjoinRoot.lift_root ha
      rw [hmap, hjr, hfr]
  have hgb : dQ.eval₂ j₀ (ι b) = 0 := by
    rw [eval₂_map, hj₀, ← Polynomial.hom_eval₂, heval, map_zero]
  let j : AdjoinRoot dQ →+* K := AdjoinRoot.lift j₀ (ι b) hgb
  have hj : j.comp i = ι.comp f := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro z
      simpa only [RingHom.comp_apply, i, AdjoinRoot.map_of, j, f, AdjoinRoot.lift_of]
        using DFunLike.congr_fun hj₀ z
    · simp only [RingHom.comp_apply, i, j, f, AdjoinRoot.map_root, AdjoinRoot.lift_root]
  refine ⟨f, fun x y hxy => (j.injective.comp hi) ?_⟩
  exact (DFunLike.congr_fun hj x).trans ((congrArg ι hxy).trans (DFunLike.congr_fun hj y).symm)

end

end MO404462Q1
