import MO404462QuarticArchimedean
import MO404462FiniteDifferent
import MO404462IdeleAPI
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units

/-! The product of the unramified Frobenius characters and six real sign
characters on the idèles of the sextic field. -/

namespace MO404462Q1

open NumberField IsDedekindDomain OMA.S_mo_404462
open scoped NumberField Classical Topology NNReal

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase
private abbrev A := AdeleRing (𝓞 M) M
private abbrev V := HeightOneSpectrum (𝓞 M)
private abbrev I := IdeleGroup (𝓞 M) M

private def finiteTerm (x : I) (v : V) : ℂˣ :=
  quarticGaloisCharacter (quarticFrobenius v) ^
    (-WithZero.log (Valued.v ((x : A).2 v)))

private theorem finiteTerm_support (x : I) : Function.HasFiniteMulSupport (finiteTerm x) := by
  apply (Filter.eventually_cofinite.mp ((AdeleRing.isUnit_iff.mp x.isUnit).2.2)).subset
  intro v hv h
  exact hv (by simp [finiteTerm, h])

private def finiteCharacter : I →* ℂˣ where
  toFun x := ∏ᶠ v, finiteTerm x v
  map_one' := finprod_eq_one_of_forall_eq_one fun v => by
    change _ ^ (-WithZero.log (Valued.v (1 : v.adicCompletion M))) = _
    simp
  map_mul' x y := by
    rw [← finprod_mul_distrib (finiteTerm_support x) (finiteTerm_support y)]
    apply finprod_congr
    intro v
    have hx := (AdeleRing.isUnit_iff.mp x.isUnit).2.1 v
    have hy := (AdeleRing.isUnit_iff.mp y.isUnit).2.1 v
    change _ ^ (-WithZero.log (Valued.v (((x : A).2 v) * ((y : A).2 v)))) = _
    rw [map_mul, WithZero.log_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy),
      neg_add, zpow_add]
    rfl

private def realSign : ℝˣ →* ℂˣ where
  toFun x := if 0 < (x : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul]
    rcases lt_or_gt_of_ne x.ne_zero with hx | hx <;>
      rcases lt_or_gt_of_ne y.ne_zero with hy | hy <;>
      simp [hx, hy, hx.le, hy.le, mul_pos_of_neg_of_neg,
        mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
        not_lt_of_ge]

private def realComponent (w : InfinitePlace M) : I →* ℝˣ :=
  Units.map (((InfinitePlace.Completion.ringEquivRealOfIsReal
    (quarticBase_isTotallyReal.isReal w)).toRingHom.comp
    ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))).toMonoidHom)

private def infiniteCharacter : I →* ℂˣ :=
  ∏ w : InfinitePlace M, realSign.comp (realComponent w)

/-- The character on the full idèle group with the prescribed finite and infinite components. -/
def quarticIdeleCharacter : IdeleGroup (𝓞 QuarticBase) QuarticBase →* ℂˣ :=
  finiteCharacter * infiniteCharacter

private theorem idele_formula (x : I) : quarticIdeleCharacter x =
    (∏ᶠ v, finiteTerm x v) * ∏ w, realSign (realComponent w x) := by
  simp [quarticIdeleCharacter, finiteCharacter, infiniteCharacter]

theorem quarticIdeleCharacter_finite (v : V) (u : (v.adicCompletion M)ˣ) :
    quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) =
      quarticGaloisCharacter (quarticFrobenius v) ^
        (-WithZero.log (Valued.v (u : v.adicCompletion M))) := by
  let x := IdeleGroup.ofAdicCompletion (𝓞 M) M v u
  have ha (w : InfinitePlace M) : realComponent w x = 1 := by
    apply Units.ext
    exact map_one (InfinitePlace.Completion.ringEquivRealOfIsReal
      (quarticBase_isTotallyReal.isReal w))
  change quarticIdeleCharacter x = _
  rw [idele_formula, finprod_eq_single _ v]
  · simp only [ha, map_one, Finset.prod_const_one, mul_one]
    unfold finiteTerm
    change _ ^ (-WithZero.log (Valued.v (Pi.mulSingle v (u : v.adicCompletion M) v))) = _
    rw [Pi.mulSingle_eq_same]
  · intro p hp
    change _ ^ (-WithZero.log (Valued.v (Pi.mulSingle v (u : v.adicCompletion M) p))) = _
    simp [Pi.mulSingle_eq_of_ne hp]

theorem quarticIdeleCharacter_unramified (v : V) (u : (v.adicCompletion M)ˣ)
    (hu : Valued.v (u : v.adicCompletion M) = 1) :
    quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) = 1 := by
  simp [quarticIdeleCharacter_finite, hu]

theorem quarticIdeleCharacter_uniformizer (v : V) (u : (v.adicCompletion M)ˣ)
    (hu : Valued.v (u : v.adicCompletion M) = WithZero.exp (-1 : ℤ)) :
    (quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) : ℂ) =
      quarticArtinPrimeValue v := by
  simp [quarticIdeleCharacter_finite, hu, quarticArtinPrimeValue]

theorem quarticIdeleCharacter_real (w : InfinitePlace M) (u : w.Completionˣ) :
    quarticIdeleCharacter (IdeleGroup.ofCompletion (𝓞 M) M w u) =
      if 0 < InfinitePlace.Completion.ringEquivRealOfIsReal
        (quarticBase_isTotallyReal.isReal w) (u : w.Completion) then 1 else -1 := by
  let x := IdeleGroup.ofCompletion (𝓞 M) M w u
  have hf (v : V) : finiteTerm x v = 1 := by
    change _ ^ (-WithZero.log (Valued.v (1 : v.adicCompletion M))) = _
    simp
  change quarticIdeleCharacter x = _
  rw [idele_formula, finprod_eq_one_of_forall_eq_one hf, one_mul, Finset.prod_eq_single w]
  · change (if 0 < InfinitePlace.Completion.ringEquivRealOfIsReal
        (quarticBase_isTotallyReal.isReal w) (Pi.mulSingle w (u : w.Completion) w)
      then _ else _) = _
    rw [Pi.mulSingle_eq_same]
  · intro v _ hv
    have h : realComponent v x = 1 := by
      apply Units.ext
      change InfinitePlace.Completion.ringEquivRealOfIsReal _
        (Pi.mulSingle w (u : w.Completion) v) = 1
      rw [Pi.mulSingle_eq_of_ne hv, map_one]
    rw [h, map_one]
  · simp

theorem quarticIdeleCharacter_pow_four (x : I) : quarticIdeleCharacter x ^ 4 = 1 := by
  rw [idele_formula, mul_pow, finprod_pow (finiteTerm_support x), ← Finset.prod_pow]
  have hf (v : V) : finiteTerm x v ^ 4 = 1 := by
    have h : quarticGaloisCharacter (quarticFrobenius v) ^ 4 = 1 :=
      Units.ext (quarticArtinPrimeValue_pow_four v)
    unfold finiteTerm
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]
  have ha (w : InfinitePlace M) : realSign (realComponent w x) ^ 4 = 1 := by
    change (if _ then _ else _) ^ 4 = _
    split
    · exact one_pow 4
    · apply Units.ext
      change (-1 : ℂ) ^ 4 = 1
      norm_num
  rw [finprod_eq_one_of_forall_eq_one hf, Finset.prod_eq_one (fun w _ => ha w), one_mul]

theorem quarticIdeleCharacter_unitary (x : I) : ‖(quarticIdeleCharacter x : ℂ)‖ = 1 := by
  have h := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (quarticIdeleCharacter_pow_four x)
  simp only [Units.val_pow_eq_pow_val, Units.val_one, norm_one, norm_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 4 ≠ 0)).mp h

private theorem all_integral_nhds :
    ∀ᶠ x : I in 𝓝 1, ∀ v : V, (x : A).2 v ∈ v.adicCompletionIntegers M := by
  have ho : IsOpen {f : FiniteAdeleRing (𝓞 M) M | ∀ v, f v ∈ v.adicCompletionIntegers M} :=
    RestrictedProduct.isOpen_forall_mem (fun v : V => Valued.isOpen_valuationSubring
      (v.adicCompletion M))
  have hc : Continuous (fun x : I => (x : A).2) := continuous_snd.comp Units.continuous_val
  exact (ho.preimage hc).mem_nhds (fun v => (v.adicCompletionIntegers M).one_mem)

private theorem finiteCharacter_continuous : Continuous finiteCharacter := by
  apply continuous_of_tendsto_nhds_one finiteCharacter
  apply tendsto_const_nhds.congr'
  have hi : ∀ᶠ x : I in 𝓝 1, ∀ v : V, (x⁻¹ : I).val.2 v ∈ v.adicCompletionIntegers M :=
    (continuous_inv.tendsto (1 : I)).eventually (by simpa using all_integral_nhds)
  filter_upwards [all_integral_nhds, hi] with x hx hy
  symm
  apply finprod_eq_one_of_forall_eq_one
  intro v
  have hmul : (x : A).2 v * (x⁻¹ : I).val.2 v = 1 :=
    congrArg (fun z : A => z.2 v) x.val_inv
  have hle : Valued.v ((x : A).2 v) ≤ 1 := hx v
  have hi' : Valued.v ((x⁻¹ : I).val.2 v) ≤ 1 := hy v
  have h : Valued.v ((x : A).2 v) = 1 := by
    apply le_antisymm hle
    calc
      1 = Valued.v ((x : A).2 v) * Valued.v ((x⁻¹ : I).val.2 v) := by
        rw [← map_mul, hmul, map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le hi'
  simp [finiteTerm, h]

theorem quarticIdeleCharacter_continuous : Continuous quarticIdeleCharacter := by
  have hr (w : InfinitePlace M) : Continuous (realSign.comp (realComponent w)) := by
    apply continuous_of_tendsto_nhds_one
    apply tendsto_const_nhds.congr'
    have hc : Continuous (fun x : I => (realComponent w x : ℝ)) :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal
        (quarticBase_isTotallyReal.isReal w)).continuous.comp
          ((continuous_apply w).comp (continuous_fst.comp Units.continuous_val))
    filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage hc).mem_nhds
      (show 0 < (realComponent w (1 : I) : ℝ) by simp)] with x hx
    change (1 : ℂˣ) = (if 0 < (realComponent w x : ℝ) then _ else _)
    change 0 < (realComponent w x : ℝ) at hx
    split
    · rfl
    · rename_i h
      exact (h hx).elim
  change Continuous (fun x : I => finiteCharacter x * infiniteCharacter x)
  apply finiteCharacter_continuous.mul
  have heq : (fun x => infiniteCharacter x) = fun x => ∏ w, realSign (realComponent w x) := by
    funext x
    simp [infiniteCharacter]
  change Continuous (fun x => infiniteCharacter x)
  rw [heq]
  exact continuous_finsetProd Finset.univ (fun w _ => hr w)

/-- A negative unit at one real place is a norm-one idèle on which the
quartic character is nontrivial. -/
theorem exists_norm_one_quarticIdeleCharacter_ne_one :
    ∃ x : I, ‖(x : A)‖ = 1 ∧ quarticIdeleCharacter x ≠ 1 := by
  let w : InfinitePlace M := Classical.choice inferInstance
  let x := IdeleGroup.ofCompletion (𝓞 M) M w (-1)
  refine ⟨x, ?_, ?_⟩
  · rw [AdeleRing.norm_apply_of_isUnit x.isUnit]
    have ha (v : InfinitePlace M) : ‖(x : A).1 v‖ ^ v.mult = 1 := by
      change ‖Pi.mulSingle w (-1 : w.Completion) v‖ ^ v.mult = 1
      by_cases h : v = w
      · subst v
        simp
      · simp [Pi.mulSingle_eq_of_ne h]
    have hf (v : V) : ‖(x : A).2 v‖ = 1 := norm_one
    rw [Finset.prod_eq_one (fun v _ => ha v), finprod_eq_one_of_forall_eq_one hf, one_mul]
  · apply_fun (fun u : ℂˣ => (u : ℂ))
    simp [x, quarticIdeleCharacter_real]

private theorem principalRealProduct (z : Mˣ) :
    (∏ w : InfinitePlace M, (realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z) : ℝ)) =
      (Algebra.norm ℚ (z : M) : ℝ) := by
  let : IsTotallyReal M := quarticBase_isTotallyReal
  let e : (M →+* ℂ) ≃ InfinitePlace M :=
    ⟨InfinitePlace.mk, InfinitePlace.embedding,
      fun f => InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal f),
      InfinitePlace.mk_embedding⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, Complex.ofReal_ratCast]
  change _ = algebraMap ℚ ℂ (Algebra.norm ℚ (z : M))
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom M ℂ) (fun f => f (z : M))
    (fun f => f (z : M)) (fun _ => rfl)]
  apply Fintype.prod_equiv e.symm
  intro w
  change ((InfinitePlace.Completion.extensionEmbeddingOfIsReal _
    (((WithAbs.equiv w.val).symm (z : M) : WithAbs w.val) : w.Completion)) : ℂ) = _
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply,
    InfinitePlace.embedding_of_isReal_apply]
  rfl

theorem quarticBase_prod_signs (z : Mˣ) :
    (∏ w : InfinitePlace M, ((SignType.sign
      (InfinitePlace.embedding_of_isReal (quarticBase_isTotallyReal.isReal w) (z : M)) : ℤ) : ℂ)) =
      if 0 < Algebra.norm ℚ (z : M) then 1 else -1 := by
  let f := fun w : InfinitePlace M => realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z)
  have he (w : InfinitePlace M) : (f w : ℝ) =
      InfinitePlace.embedding_of_isReal (quarticBase_isTotallyReal.isReal w) (z : M) :=
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe _
      ((WithAbs.equiv w.val).symm (z : M))
  calc
    _ = ∏ w, ((realSign (f w) : ℂˣ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro w _
      rw [← he]
      rcases lt_or_gt_of_ne (f w).ne_zero with h | h
      · simp [realSign, h.not_gt, sign_neg h]
      · simp [realSign, h, sign_pos h]
    _ = (↑(realSign (∏ w, f w)) : ℂ) := by rw [map_prod, Units.coe_prod]
    _ = _ := by
      change (↑(if 0 < ((∏ w, f w : ℝˣ) : ℝ) then (1 : ℂˣ) else -1) : ℂ) = _
      rw [Units.coe_prod, show (∏ w, (f w : ℝ)) = _ from principalRealProduct z]
      split <;> rename_i h <;> norm_cast at h ⊢ <;> simp [h]

theorem quarticIdeleCharacter_integral (a : 𝓞 M) (ha : a ≠ 0) :
    let z := Units.mk0 (a : M) (by exact_mod_cast ha)
    quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M z) =
      quarticIdealArtinValue (Ideal.span {a}) *
        (if 0 < Algebra.norm ℚ (a : M) then 1 else -1) := by
  intro z
  rw [idele_formula, ← map_prod]
  congr 1
  · rw [quarticIdealArtinValue_of_ne_zero (show Ideal.span {a} ≠ 0 by simpa using ha)]
    apply finprod_congr
    intro v
    change _ ^ (-WithZero.log (Valued.v (((a : M) : v.adicCompletion M)))) = _
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v ha, WithZero.log_exp, neg_neg,
      zpow_natCast]
  · change (if 0 < ((∏ w, realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z)) : ℝˣ).val
      then _ else _) = _
    have hp : (↑(∏ w, realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z)) : ℝ) =
        ∏ w, (realComponent w (IdeleGroup.unitEmbedding (𝓞 M) M z) : ℝ) :=
      map_prod (Units.coeHom ℝ) _ _
    rw [hp, principalRealProduct]
    norm_cast

/-- Descent to the idèle class group is equivalent to the explicit
reciprocity law on principal integral ideals. -/
theorem quarticIdeleCharacter_principal_iff :
    IdeleGroup.principalSubgroup (𝓞 M) M ≤ quarticIdeleCharacter.ker ↔
      ∀ a : 𝓞 M, a ≠ 0 → quarticIdealArtinValue (Ideal.span {a}) =
        if 0 < Algebra.norm ℚ (a : M) then 1 else -1 := by
  constructor
  · intro h a ha
    let z := Units.mk0 (a : M) (by exact_mod_cast ha)
    have hz : quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M z) = 1 :=
      h ⟨z, rfl⟩
    rw [quarticIdeleCharacter_integral a ha] at hz
    by_cases hp : 0 < Algebra.norm ℚ (a : M)
    · simpa [hp] using hz
    · simp [hp] at hz ⊢
      simpa using congrArg Neg.neg hz
  · intro h x hx
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 M) (z : M)
    have ha : a ≠ 0 := by
      rintro rfl
      exact z.ne_zero (by simpa using hab.symm)
    have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
    let unitOf (c : 𝓞 M) (hc : c ≠ 0) := Units.mk0 (c : M) (by exact_mod_cast hc)
    have hunit (c : 𝓞 M) (hc : c ≠ 0) :
        quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M (unitOf c hc)) = 1 := by
      rw [quarticIdeleCharacter_integral c hc, h c hc]
      split <;> simp
    have hz : z = unitOf a ha / unitOf b hb' := Units.ext hab.symm
    change quarticIdeleCharacter (IdeleGroup.unitEmbedding (𝓞 M) M z) = 1
    rw [hz, map_div, map_div, hunit a ha, hunit b hb', div_one]

theorem exists_quarticIdeleClassCharacter_of_principal
    (h : ∀ a : 𝓞 M, a ≠ 0 → quarticIdealArtinValue (Ideal.span {a}) =
      if 0 < Algebra.norm ℚ (a : M) then 1 else -1) :
    ∃ χ : IdeleClassGroup (𝓞 M) M →* ℂˣ, Continuous χ ∧
      χ.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 M) M)) =
        quarticIdeleCharacter := by
  let N := IdeleGroup.principalSubgroup (𝓞 M) M
  let χ := QuotientGroup.lift N quarticIdeleCharacter (quarticIdeleCharacter_principal_iff.mpr h)
  refine ⟨χ, ?_, rfl⟩
  exact (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr quarticIdeleCharacter_continuous

/-- At a real place the archimedean parameter in the Tate convention is
`(u,a) = (0,1)`. -/
theorem quartic_real_tate_parameter (w : InfinitePlace M) (u : w.Completionˣ) :
    (quarticIdeleCharacter (IdeleGroup.ofCompletion (𝓞 M) M w u) : ℂ) =
      (‖(u : w.Completion)‖ : ℂ) ^ ((w.mult : ℂ) * 0) *
      (InfinitePlace.Completion.extensionEmbedding w (u : w.Completion) /
        (‖(u : w.Completion)‖ : ℂ)) ^ (1 : ℤ) := by
  let r := InfinitePlace.Completion.extensionEmbeddingOfIsReal
    (quarticBase_isTotallyReal.isReal w)
  have hn : |r (u : w.Completion)| = ‖(u : w.Completion)‖ := by
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      (quarticBase_isTotallyReal.isReal w)).norm_map_of_map_zero (map_zero r) _
  have hr : r (u : w.Completion) ≠ 0 := (_root_.map_ne_zero r).mpr u.ne_zero
  rw [quarticIdeleCharacter_real, mul_zero, Complex.cpow_zero, one_mul, zpow_one,
    ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (quarticBase_isTotallyReal.isReal w)]
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply, ← hn]
  rcases lt_or_gt_of_ne hr with h | h
  · split
    · rename_i hp
      exact (not_lt.mpr h.le hp).elim
    · rw [abs_of_neg h, Complex.ofReal_neg]
      field_simp [hr]
      exact neg_one_mul _
  · split
    · rw [abs_of_pos h, div_self (Complex.ofReal_ne_zero.mpr hr)]
      rfl
    · rename_i hp
      exact (hp h).elim

/-- The negative idèle at one real place has order two. In particular it
lies in the kernel of the positive Haar modulus used by the global theorem. -/
theorem quartic_nontrivial_on_positive_modulus_kernel (δ : I →* ℝ≥0) :
    ∃ x ∈ δ.ker, quarticIdeleCharacter x ≠ 1 := by
  let w : InfinitePlace M := Classical.choice inferInstance
  let e := IdeleGroup.ofCompletion (𝓞 M) M w
  let x := e (-1)
  have hx : x ^ 2 = 1 := by
    change (e (-1)) ^ 2 = 1
    rw [← map_pow, neg_one_sq, map_one]
  have hd : δ x ^ 2 = 1 := by rw [← map_pow, hx, map_one]
  refine ⟨x, ?_, ?_⟩
  · exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hd
  · apply_fun (fun z : ℂˣ => (z : ℂ))
    simp [x, e, quarticIdeleCharacter_real]

/-- Tate's unramified condition is tested on an element and its inverse
in the valuation ring. -/
theorem quartic_tate_unramified (v : V) (u : (v.adicCompletion M)ˣ)
    (h : (u : v.adicCompletion M) ∈ v.adicCompletionIntegers M)
    (hi : ((u⁻¹ : (v.adicCompletion M)ˣ) : v.adicCompletion M) ∈ v.adicCompletionIntegers M) :
    quarticIdeleCharacter (IdeleGroup.ofAdicCompletion (𝓞 M) M v u) = 1 := by
  apply quarticIdeleCharacter_unramified
  apply le_antisymm h
  calc
    1 = Valued.v (u : v.adicCompletion M) * Valued.v ((u⁻¹ : (v.adicCompletion M)ˣ) : v.adicCompletion M) := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right zero_le hi

end
end MO404462Q1

