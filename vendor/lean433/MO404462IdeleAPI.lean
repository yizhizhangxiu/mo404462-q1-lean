/-
Adapted from Mathlib/NumberTheory/NumberField/AdeleRing.lean (9a422c5).
Copyright (c) 2024 Salvatore Mercuri, María Inés de Frutos-Fernández.
Released under Apache 2.0. See ../fermats-last-theorem/LICENSE.
-/
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Compatibility with the idèle notation used by Mathlib at 9a422c5.
The maps are the same one-place inclusions and diagonal principal map.
The adelic norm on units is the product of the local absolute values. -/

noncomputable section
open IsDedekindDomain
open scoped NumberField Classical

namespace NumberField

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

abbrev IdeleGroup := (AdeleRing R K)ˣ

namespace IdeleGroup

def unitEmbedding : Kˣ →* IdeleGroup R K :=
  Units.map (algebraMap K (AdeleRing R K)).toMonoidHom

def ofCompletion (w : InfinitePlace K) : w.Completionˣ →* IdeleGroup R K :=
  Units.map ((MonoidHom.mulSingle InfinitePlace.Completion w).prod (1 : w.Completion →* FiniteAdeleRing R K))

def ofAdicCompletion (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ →* IdeleGroup R K :=
  let A := fun w : HeightOneSpectrum R => w.adicCompletionIntegers K
  let m : v.adicCompletion K →* FiniteAdeleRing R K :=
    ⟨⟨RestrictedProduct.mulSingle A v, RestrictedProduct.mulSingle_one A v⟩,
      RestrictedProduct.mulSingle_mul A v⟩
  Units.map ((1 : v.adicCompletion K →* InfiniteAdeleRing K).prod m)

abbrev principalSubgroup : Subgroup (IdeleGroup R K) := (unitEmbedding R K).range

end IdeleGroup

abbrev IdeleClassGroup := IdeleGroup R K ⧸ IdeleGroup.principalSubgroup R K

namespace AdeleRing

variable {R K}
set_option backward.isDefEq.respectTransparency false in
theorem isUnit_iff {x : AdeleRing R K} : IsUnit x ↔ (∀ v, x.1 v ≠ 0) ∧ (∀ v, x.2 v ≠ 0) ∧
    ∀ᶠ v in Filter.cofinite, Valued.v (x.2 v) = 1 := by
  obtain ⟨a, b⟩ := x
  change IsUnit (a, b) ↔ (∀ v, a v ≠ 0) ∧ (∀ v, b v ≠ 0) ∧ _
  rw [Prod.isUnit_iff, Pi.isUnit_iff, FiniteAdeleRing.isUnit_iff]
  simp_rw [isUnit_iff_ne_zero]

variable [NumberField K] [Module.Finite ℤ R] [Module.Free ℤ R]

instance : Norm (AdeleRing R K) where
  norm x := if IsUnit x then (∏ w, ‖x.1 w‖ ^ w.mult) * ∏ᶠ v, ‖x.2 v‖ else 0

theorem norm_apply_of_isUnit {x : AdeleRing R K} (hx : IsUnit x) :
    ‖x‖ = (∏ w, ‖x.1 w‖ ^ w.mult) * ∏ᶠ v, ‖x.2 v‖ := if_pos hx

end AdeleRing
end NumberField
end
