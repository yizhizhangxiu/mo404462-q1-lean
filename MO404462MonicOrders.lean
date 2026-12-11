import MO404462Subfields
import Mathlib.RingTheory.AdjoinRoot

/-! Injective maps of monic orders, and the coprime-degree argument for their
rational compositum. -/

open Polynomial

namespace MO404462Q1

noncomputable section

theorem adjoinRoot_map_injective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) {p : A[X]} (hm : p.Monic) :
    Function.Injective (AdjoinRoot.map f p (p.map f) dvd_rfl) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  have hmapped : AdjoinRoot.map f p (p.map f) dvd_rfl (AdjoinRoot.mk p q) =
      AdjoinRoot.mk (p.map f) (q.map f) := by
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  rw [hmapped, AdjoinRoot.mk_eq_zero] at ha
  exact AdjoinRoot.mk_eq_zero.mpr ((map_dvd_map f hf hm).mp ha)

/-- An irreducible polynomial over the rationals stays irreducible over an
extension whose degree is coprime to its degree. -/
theorem irreducible_map_rat_of_coprime {F : Type*} [Field F] [Algebra ℚ F] {f : ℚ[X]}
    (hf : Irreducible f) (hc : Nat.Coprime f.natDegree (Module.finrank ℚ F)) :
    Irreducible (f.map (algebraMap ℚ F)) := by
  let h := f.map (algebraMap ℚ F)
  have hd : h.natDegree = f.natDegree := natDegree_map _
  have hn : h ≠ 0 := map_ne_zero hf.ne_zero
  obtain ⟨r, hr, hdiv⟩ :=
    exists_irreducible_of_natDegree_pos (show 0 < h.natDegree from hd.symm ▸ hf.natDegree_pos)
  let : Fact (Irreducible r) := ⟨hr⟩
  let L := AdjoinRoot r
  let x : L := AdjoinRoot.root r
  have hh : aeval x h = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hdiv
  have hx : aeval x f = 0 := by
    rw [← aeval_map_algebraMap F]
    exact hh
  have hfin : Module.finrank F L = r.natDegree := finrank_quotient_span_eq_natDegree
  have ht : Module.finrank ℚ L = Module.finrank ℚ F * r.natDegree := by
    rw [← hfin, Module.finrank_mul_finrank]
  have hdv := degree_dvd_of_root hf hx
  rw [ht] at hdv
  have hle := Nat.le_of_dvd hr.natDegree_pos (hc.dvd_of_dvd_mul_left hdv)
  exact (associated_of_dvd_of_natDegree_le hdiv hn (hd.trans_le hle)).irreducible hr

end

end MO404462Q1
