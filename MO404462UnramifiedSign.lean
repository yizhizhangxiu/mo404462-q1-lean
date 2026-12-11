import Mathlib
import Definitions.Def_ArtinL_Abelian

/- Adapted from P2M/Sol/S_ArtinL_Abelian_apply_artinSymbol_eq_prod_sign_of_sub_one_mem_conductor_u0.lean,
   anthropics/fermats-last-theorem, commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
   Copyright 2026 Anthropic, PBC. Apache-2.0. The argument below exposes the
   totally-positive ray law and weak approximation as explicit inputs. -/
namespace MO404462UnramifiedSign
open NumberField NumberField.InfinitePlace IsDedekindDomain Deep.NTSupply LanglandsTunnell.P2.Artin

open scoped IsMulCommutative

noncomputable section

namespace ArtinSigns

open NumberField.ComplexEmbedding

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def toC (τ : K →+* ℝ) : K →+* ℂ := (algebraMap ℝ ℂ).comp τ

omit [NumberField K] in
@[local simp] theorem toC_apply (τ : K →+* ℝ) (x : K) : toC τ x = (τ x : ℂ) := rfl

omit [NumberField K] in
theorem isReal_toC (τ : K →+* ℝ) : ComplexEmbedding.IsReal (toC τ) := by
  rw [ComplexEmbedding.isReal_iff]
  ext x
  simp [ComplexEmbedding.conjugate_coe_eq, toC_apply, Complex.conj_ofReal]

omit [NumberField K] in
theorem conjugate_toC (τ : K →+* ℝ) : conjugate (toC τ) = toC τ := (isReal_toC τ)

def realEquiv : (K →+* ℝ) ≃ {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} where
  toFun τ := ⟨toC τ, isReal_toC τ⟩
  invFun φ := φ.2.embedding
  left_inv τ := by
    ext x
    apply Complex.ofReal_injective
    rw [ComplexEmbedding.IsReal.coe_embedding_apply]
    rfl
  right_inv φ := by
    apply Subtype.ext
    ext x
    show (((φ.2.embedding x : ℝ)) : ℂ) = φ.1 x
    exact ComplexEmbedding.IsReal.coe_embedding_apply φ.2 x

def placeEquiv : (K →+* ℝ) ≃ {w : InfinitePlace K // w.IsReal} := realEquiv.trans InfinitePlace.mkReal

omit [NumberField K] in
theorem placeEquiv_coe (τ : K →+* ℝ) : ((placeEquiv τ : {w : InfinitePlace K // w.IsReal}) : InfinitePlace K) =
    InfinitePlace.mk (toC τ) := by
  simp [placeEquiv, realEquiv, InfinitePlace.mkReal_coe]

omit [NumberField K] in
theorem embedding_placeEquiv (τ : K →+* ℝ) :
    ((placeEquiv τ : {w : InfinitePlace K // w.IsReal}) : InfinitePlace K).embedding = toC τ := by
  rw [placeEquiv_coe]
  exact InfinitePlace.embedding_mk_eq_of_isReal (isReal_toC τ)

omit [NumberField K] in
theorem embedding_of_isReal_placeEquiv (τ : K →+* ℝ) (x : K) :
    (embedding_of_isReal (placeEquiv τ).2 x : ℝ) = τ x := by
  have h := embedding_of_isReal_apply (placeEquiv τ).2 x
  rw [embedding_placeEquiv, toC_apply] at h
  exact_mod_cast h

section galois
variable [IsGalois K L]

omit [NumberField K] [NumberField L] in
theorem exists_above (τ : K →+* ℝ) : ∃ φ : L →+* ℂ, φ.comp (algebraMap K L) = toC τ := by
  obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (k := K) (K := L) (InfinitePlace.mk (toC τ))
  have h := hw
  simp only at h
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk, InfinitePlace.mk_eq_iff] at h
  rcases h with h | h
  · exact ⟨w.embedding, h⟩
  · refine ⟨conjugate w.embedding, ?_⟩
    rw [← h]; rfl

omit [NumberField L] in
omit [NumberField K] in
theorem exists_isConj (τ : K →+* ℝ) (φ : L →+* ℂ) (hφ : φ.comp (algebraMap K L) = toC τ) :
    ∃ σ : L ≃ₐ[K] L, ComplexEmbedding.IsConj φ σ := by
  obtain ⟨σ, hσ⟩ := exists_comp_symm_eq_of_comp_eq (conjugate φ) φ (by
    rw [show (conjugate φ).comp (algebraMap K L) = conjugate (φ.comp (algebraMap K L)) from rfl, hφ, conjugate_toC])
  refine ⟨σ, ?_⟩

  ext x
  have := congrArg (fun f : L →+* ℂ => f (σ x)) hσ
  simpa [ComplexEmbedding.IsConj, RingHom.comp_apply] using this

noncomputable def phiτ (τ : K →+* ℝ) : L →+* ℂ := (exists_above (L := L) τ).choose
omit [NumberField K] [NumberField L] in
theorem phiτ_spec (τ : K →+* ℝ) : (phiτ (L := L) τ).comp (algebraMap K L) = toC τ := (exists_above (L := L) τ).choose_spec
noncomputable def cτ (τ : K →+* ℝ) : L ≃ₐ[K] L := (exists_isConj τ (phiτ τ) (phiτ_spec τ)).choose
omit [NumberField L] in
omit [NumberField K] in
theorem isConj_cτ (τ : K →+* ℝ) : ComplexEmbedding.IsConj (phiτ (L := L) τ) (cτ τ) := (exists_isConj τ (phiτ τ) (phiτ_spec τ)).choose_spec

omit [NumberField L] in
omit [NumberField K] in
theorem cτ_mul_cτ (τ : K →+* ℝ) : cτ (L := L) τ * cτ τ = 1 := by
  have h1 := isConj_cτ (L := L) τ
  have h2 : cτ (L := L) τ = (cτ τ).symm := ComplexEmbedding.IsConj.ext h1 h1.symm
  calc cτ (L := L) τ * cτ τ = cτ τ * (cτ τ).symm := by rw [← h2]
    _ = 1 := by ext x; simp

variable [IsMulCommutative (L ≃ₐ[K] L)]

omit [NumberField L] in
omit [NumberField K] in
theorem mem_stabilizer_iff (τ : K →+* ℝ) (w : InfinitePlace L) (hw : w.comap (algebraMap K L) = InfinitePlace.mk (toC τ))
    (σ : L ≃ₐ[K] L) : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w ↔ σ = 1 ∨ σ = cτ τ := by

  have h := hw
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk, InfinitePlace.mk_eq_iff] at h
  have hφ' : ∃ φ' : L →+* ℂ, InfinitePlace.mk φ' = w ∧ φ'.comp (algebraMap K L) = toC τ := by
    rcases h with h | h
    · exact ⟨w.embedding, InfinitePlace.mk_embedding w, h⟩
    · exact ⟨conjugate w.embedding, by rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding], by rw [← h]; rfl⟩
  obtain ⟨φ', hw', hφ'τ⟩ := hφ'
  obtain ⟨ν, hν⟩ := exists_comp_symm_eq_of_comp_eq φ' (phiτ (L := L) τ) (by rw [hφ'τ, phiτ_spec])

  have hφ'eq : φ' = (phiτ (L := L) τ).comp (ν : L →+* L) := by
    rw [← hν]; ext x; simp
  rw [← hw', InfinitePlace.mem_stabilizer_mk_iff, hφ'eq]
  have key : ComplexEmbedding.IsConj ((phiτ (L := L) τ).comp (ν : L →+* L)) (cτ τ) := by
    have := (isConj_cτ (L := L) τ).comp ν
    rwa [show ν⁻¹ * cτ (L := L) τ * ν = cτ τ from by rw [mul_comm ν⁻¹ (cτ τ), mul_assoc, inv_mul_cancel, mul_one]] at this
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (ComplexEmbedding.IsConj.ext h key)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr key

omit [NumberField L] in
omit [NumberField K] in
theorem isPlusAt_iff (ψ : (L ≃ₐ[K] L) →* ℂˣ) (τ : K →+* ℝ) :
    ArtinL.Abelian.IsPlusAt ψ (InfinitePlace.mk (toC τ)) ↔ ψ (cτ τ) = 1 := by
  constructor
  · intro h
    have hw : (InfinitePlace.mk (phiτ (L := L) τ)).comap (algebraMap K L) = InfinitePlace.mk (toC τ) := by
      rw [InfinitePlace.comap_mk, phiτ_spec]
    exact h _ hw (cτ τ) ((mem_stabilizer_iff τ _ hw _).2 (Or.inr rfl))
  · intro h w hw σ hσ
    rcases (mem_stabilizer_iff τ w hw σ).1 hσ with rfl | rfl
    · exact map_one ψ
    · exact h

omit [IsMulCommutative (L ≃ₐ[K] L)] in
omit [NumberField L] in
omit [NumberField K] in
theorem apply_cτ_sq (ψ : (L ≃ₐ[K] L) →* ℂˣ) (τ : K →+* ℝ) : ψ (cτ τ) * ψ (cτ τ) = 1 := by
  rw [← map_mul, cτ_mul_cτ, map_one]

omit [IsMulCommutative (L ≃ₐ[K] L)] in
omit [NumberField L] in
omit [NumberField K] in
theorem coe_apply_cτ (ψ : (L ≃ₐ[K] L) →* ℂˣ) (τ : K →+* ℝ) :
    ((ψ (cτ τ) : ℂˣ) : ℂ) = if ψ (cτ τ) = 1 then 1 else -1 := by
  split_ifs with h
  · rw [h]; rfl
  · have hsq : ((ψ (cτ τ) : ℂˣ) : ℂ) * ((ψ (cτ τ) : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, apply_cτ_sq, Units.val_one]
    rcases mul_self_eq_one_iff.1 hsq with h' | h'
    · exact absurd (Units.ext h') h
    · exact h'

end galois

theorem principalUnit_mul (a b : 𝓞 K) (ha : a ≠ 0) (hb : b ≠ 0) :
    principalUnit K (a * b) (mul_ne_zero ha hb) = principalUnit K a ha * principalUnit K b hb := by
  apply Units.ext
  rw [Units.val_mul, principalUnit_val, principalUnit_val, principalUnit_val, ← FractionalIdeal.coeIdeal_mul,
    Ideal.span_singleton_mul_span_singleton]

omit [NumberField K] in
theorem sub_one_mem_of_mul {I : Ideal (𝓞 K)} {a b : 𝓞 K} (ha : a - 1 ∈ I) (hb : b - 1 ∈ I) : a * b - 1 ∈ I := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  exact I.add_mem (I.mul_mem_left _ hb) ha

end ArtinSigns


end


open scoped Classical in

theorem principal_sign
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (ψ : (L ≃ₐ[K] L) →* ℂˣ)
    (hweak : ∃ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ ∧
      (∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ 𝔣 →
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.under (𝓞 K) = v.asIdeal →
          Q.inertia (L ≃ₐ[K] L) = ⊥) ∧
      (∀ (α : 𝓞 K) (hα : α ≠ 0) (𝔪 : Ideal (𝓞 K))
        (hc : principalUnit K α hα ∈ coprimeToModulus K 𝔪) (c : (K →+* ℝ) → (L ≃ₐ[K] L)),
        α - 1 ∈ 𝔣 →
        (∀ τ : K →+* ℝ, ∃ φ : L →+* ℂ,
          (∀ x : K, φ (algebraMap K L x) = τ x) ∧ ComplexEmbedding.IsConj φ (c τ)) →
        artinSymbol K L 𝔪 ⟨principalUnit K α hα, hc⟩ =
          ∏ τ ∈ Finset.univ.filter (fun τ : K →+* ℝ => τ (algebraMap (𝓞 K) K α) < 0), c τ))
    (happrox : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ N : Set (K →+* ℝ),
      ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ I ∧
        ∀ τ : K →+* ℝ, τ (algebraMap (𝓞 K) K a) < 0 ↔ τ ∈ N)
    (hpositive : ∀ (I : Ideal (𝓞 K)) (a : 𝓞 K) (ha : a ≠ 0)
      (hc : principalUnit K a ha ∈ coprimeToModulus K I),
      (∀ τ : K →+* ℝ, 0 < τ (a : K)) → ψ (artinSymbol K L I ⟨principalUnit K a ha, hc⟩) = 1)
    (𝔪 : Ideal (𝓞 K)) (α : 𝓞 K) (hα : α ≠ 0) (hc : principalUnit K α hα ∈ coprimeToModulus K 𝔪)
    (h1 : α - 1 ∈ ArtinL.Abelian.conductor ψ) :
    ((ψ (artinSymbol K L 𝔪 ⟨principalUnit K α hα, hc⟩) : ℂˣ) : ℂ) =
      ∏ w ∈ (Finset.univ.filter fun w : {w : InfinitePlace K // w.IsReal} =>
          ¬ ArtinL.Abelian.IsPlusAt ψ w.1),
        ((SignType.sign (embedding_of_isReal w.2 (α : K)) : ℤ) : ℂ) := by
  classical

  obtain ⟨𝔣₀, h𝔣₀, -, hrec⟩ := hweak
  have h𝔪₁0 : ArtinL.Abelian.conductor ψ * 𝔣₀ ≠ ⊥ := mul_ne_zero (ArtinL.Abelian.conductor_ne_bot ψ) h𝔣₀

  obtain ⟨γ, hγ0, hγ1, hγsign⟩ := happrox
    (ArtinL.Abelian.conductor ψ * 𝔣₀) h𝔪₁0 {τ : K →+* ℝ | τ (algebraMap (𝓞 K) K α) < 0}
  simp only [Set.mem_ofPred_eq] at hγsign
  have hγf : γ - 1 ∈ ArtinL.Abelian.conductor ψ := Ideal.mul_le_left hγ1
  have hγ𝔣₀ : γ - 1 ∈ 𝔣₀ := Ideal.mul_le_right hγ1

  have hcα : principalUnit K α hα ∈ coprimeToModulus K (ArtinL.Abelian.conductor ψ) :=
    principalUnit_mem_coprimeToModulus K hα h1
  have hcγ : principalUnit K γ hγ0 ∈ coprimeToModulus K (ArtinL.Abelian.conductor ψ) :=
    principalUnit_mem_coprimeToModulus K hγ0 hγf
  have hβ1 : α * γ - 1 ∈ ArtinL.Abelian.conductor ψ := ArtinSigns.sub_one_mem_of_mul h1 hγf
  have hcβ : principalUnit K (α * γ) (mul_ne_zero hα hγ0) ∈ coprimeToModulus K (ArtinL.Abelian.conductor ψ) :=
    principalUnit_mem_coprimeToModulus K (mul_ne_zero hα hγ0) hβ1

  have hα0' : ∀ τ : K →+* ℝ, τ (algebraMap (𝓞 K) K α) ≠ 0 := fun τ =>
    (map_ne_zero τ).2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hα)
  have hγ0' : ∀ τ : K →+* ℝ, τ (algebraMap (𝓞 K) K γ) ≠ 0 := fun τ =>
    (map_ne_zero τ).2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hγ0)

  have hpos : ∀ τ : K →+* ℝ, 0 < τ ((α * γ : 𝓞 K) : K) := by
    intro τ
    rw [show ((α * γ : 𝓞 K) : K) = algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K γ from by push_cast; rfl, map_mul]
    rcases lt_or_gt_of_ne (hα0' τ) with h | h
    · exact mul_pos_of_neg_of_neg h ((hγsign τ).2 h)
    · have hγ' : ¬ τ (algebraMap (𝓞 K) K γ) < 0 := fun hγ => lt_asymm h ((hγsign τ).1 hγ)
      exact mul_pos h (lt_of_le_of_ne (not_lt.1 hγ') (hγ0' τ).symm)
  have hone := hpositive (ArtinL.Abelian.conductor ψ)
    (α * γ) (mul_ne_zero hα hγ0) hcβ hpos
  have hmul : (⟨principalUnit K (α * γ) (mul_ne_zero hα hγ0), hcβ⟩ : ↥(coprimeToModulus K (ArtinL.Abelian.conductor ψ))) =
      ⟨principalUnit K α hα, hcα⟩ * ⟨principalUnit K γ hγ0, hcγ⟩ :=
    Subtype.ext (ArtinSigns.principalUnit_mul α γ hα hγ0)
  rw [hmul, map_mul, map_mul] at hone

  have hrecγ := hrec γ hγ0 (ArtinL.Abelian.conductor ψ) hcγ (fun τ => ArtinSigns.cτ (L := L) τ) hγ𝔣₀
    (fun τ => ⟨ArtinSigns.phiτ (L := L) τ, fun x => by
      simpa [ArtinSigns.toC_apply] using congrArg (fun f : K →+* ℂ => f x) (ArtinSigns.phiτ_spec (L := L) τ), ArtinSigns.isConj_cτ τ⟩)

  have hval : artinSymbol K L 𝔪 ⟨principalUnit K α hα, hc⟩ =
      artinSymbol K L (ArtinL.Abelian.conductor ψ) ⟨principalUnit K α hα, hcα⟩ := rfl
  rw [hval]

  have hinv : ∀ τ : K →+* ℝ, (ψ (ArtinSigns.cτ (L := L) τ))⁻¹ = ψ (ArtinSigns.cτ τ) := fun τ =>
    inv_eq_of_mul_eq_one_right (ArtinSigns.apply_cτ_sq ψ τ)
  have hLHS : ψ (artinSymbol K L (ArtinL.Abelian.conductor ψ) ⟨principalUnit K α hα, hcα⟩) =
      ∏ τ ∈ Finset.univ.filter (fun τ : K →+* ℝ => τ (algebraMap (𝓞 K) K α) < 0), ψ (ArtinSigns.cτ (L := L) τ) := by
    rw [eq_inv_of_mul_eq_one_left hone, hrecγ, map_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr ?_ (fun τ _ => hinv τ)
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hγsign τ
  rw [hLHS, Units.coe_prod, Finset.prod_filter]

  have hR : (∏ w ∈ (Finset.univ.filter fun w : {w : InfinitePlace K // w.IsReal} => ¬ ArtinL.Abelian.IsPlusAt ψ w.1),
        ((SignType.sign (embedding_of_isReal w.2 (α : K)) : ℤ) : ℂ)) =
      ∏ τ : K →+* ℝ, (if ¬ ArtinL.Abelian.IsPlusAt ψ (InfinitePlace.mk (ArtinSigns.toC τ)) then
        ((SignType.sign (τ (algebraMap (𝓞 K) K α)) : ℤ) : ℂ) else 1) := by
    rw [Finset.prod_filter]
    refine (Fintype.prod_equiv ArtinSigns.placeEquiv _ _ (fun τ => ?_)).symm
    rw [ArtinSigns.embedding_of_isReal_placeEquiv, ArtinSigns.placeEquiv_coe]
  rw [hR]
  refine Finset.prod_congr rfl (fun τ _ => ?_)
  rw [ArtinSigns.isPlusAt_iff, ArtinSigns.coe_apply_cτ]
  by_cases hs : τ (algebraMap (𝓞 K) K α) < 0 <;> by_cases hp : ψ (ArtinSigns.cτ (L := L) τ) = 1
  · simp [hs, hp]
  · simp [hs, hp, sign_neg hs]
  · simp [hs, hp]
  · have hgt : 0 < τ (algebraMap (𝓞 K) K α) := lt_of_le_of_ne (not_lt.1 hs) (hα0' τ).symm
    simp [hs, hp, sign_pos hgt]

end MO404462UnramifiedSign
