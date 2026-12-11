
import MO404462Field
import MO404462SexticCertificate
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A polynomial certificate for the cyclic quartic extension underlying
the Hecke factor of the target zeta function. -/

namespace MO404462Q1

open Polynomial PolynomialCertificate QuarticCertificate OMA.S_mo_404462

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩

private abbrev K := AdjoinRoot definingPolynomial

private theorem coeff_polynomial (v : List ℚ) (n : ℕ) :
    (polynomial v).coeff n = v.getD n 0 := by
  induction v generalizing n with
  | nil => simp [polynomial]
  | cons a v ih =>
    cases n with
    | zero => simp [polynomial]
    | succ n => simp [polynomial, coeff_X_mul, ih]

private theorem natDegree_polynomial_le (v : List ℚ) :
    (polynomial v).natDegree ≤ v.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_polynomial, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private abbrev Q := polynomial reducedCoefficients
private abbrev R := AdjoinRoot Q

private theorem Q_degree : Q.natDegree = 24 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_polynomial_le _
  · rw [coeff_polynomial]
    decide

private theorem Q_monic : Q.Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, Q_degree, coeff_polynomial]
  decide

local instance : Nontrivial R := AdjoinRoot.nontrivial Q
  (by rw [degree_eq_natDegree Q_monic.ne_zero, Q_degree]; decide)

local instance : Module.Finite ℚ R := Q_monic.finite_adjoinRoot

private def ev (v : List ℚ) : R := aeval (AdjoinRoot.root Q) (polynomial v)

private theorem Q_root : aeval (AdjoinRoot.root Q) Q = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

private theorem ev_comp (f v : List ℚ) :
    ev (composeMod reducedCoefficients f v) = aeval (ev v) (polynomial f) :=
  aeval_composeMod Q_root f v

private theorem ev_identity : ev [0, 1] = AdjoinRoot.root Q := by
  simp [ev, polynomial]

private def originalToReduced : K ≃ₐ[ℚ] R := by
  let f := AdjoinRoot.liftAlgHom definingPolynomial (Algebra.ofId ℚ R) (ev originalGenerator)
    (polynomial_targetCoefficients ▸ zero_of_composeMod original_root_check Q_root)
  have hdim : Module.finrank ℚ K = Module.finrank ℚ R := by
    exact (finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree).trans
      (finrank_quotient_span_eq_natDegree.trans Q_degree).symm
  exact AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hdim).mp f.injective⟩

private def substitution (v : List ℚ)
    (hv : composeMod reducedCoefficients reducedCoefficients v = []) : R →ₐ[ℚ] R :=
  AdjoinRoot.liftAlgHom Q (Algebra.ofId ℚ R) (ev v) (zero_of_composeMod hv Q_root)

private theorem substitution_root (v : List ℚ) (hv) :
    substitution v hv (AdjoinRoot.root Q) = ev v :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem substitution_eval (v : List ℚ) (hv) (w : List ℚ) :
    substitution v hv (ev w) = ev (composeMod reducedCoefficients w v) := by
  rw [ev_comp]
  change substitution v hv (aeval (AdjoinRoot.root Q) (polynomial w)) = _
  rw [← aeval_algHom_apply, substitution_root]

private def a := substitution quarticGeneratorImage quartic_root_check
private def b := substitution normalizerImage normalizer_root_check

private theorem a_square_root : (a ^ 2 : R →ₐ[ℚ] R) (AdjoinRoot.root Q) = ev squareImage := by
  change a (a (AdjoinRoot.root Q)) = _
  rw [a, substitution_root, substitution_eval, quartic_square_check]

private theorem a_four : a ^ 4 = 1 := by
  apply AdjoinRoot.algHom_ext
  change (a ^ 2 : R →ₐ[ℚ] R) ((a ^ 2 : R →ₐ[ℚ] R) (AdjoinRoot.root Q)) = AdjoinRoot.root Q
  rw [a_square_root]
  change (a ^ 2 : R →ₐ[ℚ] R) (aeval (AdjoinRoot.root Q) (polynomial squareImage)) = _
  rw [← aeval_algHom_apply, a_square_root, ← ev_comp, square_square_check, ev_identity]

private theorem a_square_ne_one : a ^ 2 ≠ 1 := by
  intro h
  have hval := a_square_root
  rw [h] at hval
  change AdjoinRoot.root Q = ev squareImage at hval
  have he : aeval (AdjoinRoot.root Q) (polynomial squareImage - X) = 0 := by
    rw [map_sub, aeval_X]
    exact sub_eq_zero.mpr hval.symm
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at he
  have hbound : (polynomial squareImage - X).natDegree ≤ 23 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (natDegree_polynomial_le _) (by simp))
  have hn : polynomial squareImage - X ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hz
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, sub_zero, Polynomial.coeff_zero,
      coeff_polynomial] at hc
    exact (by decide +kernel : squareImage.getD 0 0 ≠ 0) hc
  have hh := (Polynomial.natDegree_le_of_dvd he hn).trans hbound
  rw [Q_degree] at hh
  omega

private theorem b_square : b ^ 2 = a ^ 2 := by
  apply AdjoinRoot.algHom_ext
  rw [a_square_root]
  change b (b (AdjoinRoot.root Q)) = _
  rw [b, substitution_root, substitution_eval, normalizer_square_check]

private theorem a_b_a : a * b * a = b := by
  apply AdjoinRoot.algHom_ext
  change a (b (a (AdjoinRoot.root Q))) = b (AdjoinRoot.root Q)
  rw [a, b, substitution_root, substitution_eval, substitution_eval, substitution_root,
    quartic_inversion_check]

private def automorphism (f : R →ₐ[ℚ] R) (h : f ^ 4 = 1) : R ≃ₐ[ℚ] R :=
  AlgEquiv.ofAlgHom f (f ^ 3)
    (show f * f ^ 3 = 1 by rw [← pow_succ', h])
    (show f ^ 3 * f = 1 by rw [← pow_succ, h])

private def reducedQuarticGenerator : R ≃ₐ[ℚ] R := automorphism a a_four

private def reducedQuarticNormalizer : R ≃ₐ[ℚ] R :=
  automorphism b (by rw [show 4 = 2 * 2 from rfl, pow_mul, b_square, ← pow_mul, a_four])

/-- A generator of the cyclic order-four subgroup of the target automorphism group. -/
def quarticGenerator : K ≃ₐ[ℚ] K :=
  originalToReduced.symm.autCongr reducedQuarticGenerator

/-- An automorphism that inverts the generator under conjugation. -/
def quarticNormalizer : K ≃ₐ[ℚ] K :=
  originalToReduced.symm.autCongr reducedQuarticNormalizer

theorem quarticGenerator_order : orderOf quarticGenerator = 4 := by
  have h := originalToReduced.symm.autCongr.orderOf_eq reducedQuarticGenerator
  rw [quarticGenerator, h]
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1)
    (fun h => a_square_ne_one (congrArg AlgEquiv.toAlgHom h))
    (AlgEquiv.coe_toAlgHom_injective a_four)

theorem quarticNormalizer_pow_four : quarticNormalizer ^ 4 = 1 := by
  have h : reducedQuarticNormalizer ^ 4 = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    change b ^ 4 = 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, b_square, ← pow_mul, a_four]
  unfold quarticNormalizer
  rw [← map_pow, h, map_one]

theorem quarticNormalizer_inversion :
    quarticNormalizer * quarticGenerator * quarticNormalizer⁻¹ = quarticGenerator⁻¹ := by
  have h : reducedQuarticGenerator * reducedQuarticNormalizer * reducedQuarticGenerator =
      reducedQuarticNormalizer := AlgEquiv.coe_toAlgHom_injective a_b_a
  have he := congrArg originalToReduced.symm.autCongr h
  simp only [map_mul] at he
  change quarticGenerator * quarticNormalizer * quarticGenerator = quarticNormalizer at he
  calc
    _ = quarticGenerator⁻¹ * (quarticGenerator * quarticNormalizer * quarticGenerator) *
        quarticNormalizer⁻¹ := by group
    _ = _ := by rw [he, mul_inv_cancel_right]

/-- The fixed field of the verified order-four subgroup. -/
def QuarticBase : IntermediateField ℚ K :=
  IntermediateField.fixedField (Subgroup.zpowers quarticGenerator)

/-- The quadratic intermediate fixed field for the Hecke factorization. -/
def QuadraticFixedField : IntermediateField ℚ K :=
  IntermediateField.fixedField (Subgroup.zpowers (quarticGenerator ^ 2))

theorem quarticBase_relDegree : Module.finrank QuarticBase K = 4 := by
  rw [QuarticBase, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
    quarticGenerator_order]

theorem quarticBase_degree : Module.finrank ℚ QuarticBase = 6 := by
  have h := Module.finrank_mul_finrank ℚ QuarticBase K
  have hK : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  rw [quarticBase_relDegree, hK] at h
  omega

theorem quadraticFixedField_relDegree : Module.finrank QuadraticFixedField K = 2 := by
  rw [QuadraticFixedField, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
    orderOf_pow, quarticGenerator_order]
  decide

theorem quadraticFixedField_degree : Module.finrank ℚ QuadraticFixedField = 12 := by
  have h := Module.finrank_mul_finrank ℚ QuadraticFixedField K
  have hK : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  rw [quadraticFixedField_relDegree, hK] at h
  omega

instance : IsGalois QuarticBase K :=
  IsGalois.of_fixed_field K (Subgroup.zpowers quarticGenerator)

instance : IsCyclic (K ≃ₐ[QuarticBase] K) :=
  (IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers quarticGenerator)).isCyclic.mp inferInstance


theorem quarticNormalizer_mem_normalizer :
    quarticNormalizer ∈ Subgroup.normalizer (Subgroup.zpowers quarticGenerator : Set (K ≃ₐ[ℚ] K)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers (quarticNormalizer * quarticGenerator * quarticNormalizer⁻¹) =
    Subgroup.zpowers quarticGenerator
  rw [quarticNormalizer_inversion, Subgroup.zpowers_inv]

private theorem normalizer_maps_fixedField (H : Subgroup (K ≃ₐ[ℚ] K))
    (b : K ≃ₐ[ℚ] K) (hb : b ∈ Subgroup.normalizer (H : Set (K ≃ₐ[ℚ] K))) (x : IntermediateField.fixedField H) :
    b x ∈ IntermediateField.fixedField H := by
  apply (IntermediateField.mem_fixedField_iff H _).2
  intro u hu
  have hbu := (Subgroup.mem_normalizer_iff''.mp hb u).mp hu
  have hx := (IntermediateField.mem_fixedField_iff H _).mp x.property _ hbu
  calc
    u (b x) = b ((b⁻¹ * u * b) x) := by
      change (u * b) (x : K) = (b * (b⁻¹ * u * b)) (x : K)
      congr 1
      group
    _ = b x := congrArg b hx

/-- The automorphism of the sextic fixed field that transports the quartic
character to its inverse under Artin reciprocity. -/
def quarticBaseNormalizer : QuarticBase ≃ₐ[ℚ] QuarticBase :=
  RingEquiv.toRatAlgEquiv {
    toFun x := ⟨quarticNormalizer x,
      normalizer_maps_fixedField _ _ quarticNormalizer_mem_normalizer x⟩
    invFun x := ⟨quarticNormalizer⁻¹ x,
      normalizer_maps_fixedField _ _ (inv_mem quarticNormalizer_mem_normalizer) x⟩
    left_inv x := Subtype.ext (quarticNormalizer.symm_apply_apply x)
    right_inv x := Subtype.ext (quarticNormalizer.apply_symm_apply x)
    map_mul' x y := Subtype.ext (map_mul quarticNormalizer (x : K) (y : K))
    map_add' x y := Subtype.ext (map_add quarticNormalizer (x : K) (y : K)) }

@[simp]
theorem quarticBaseNormalizer_apply (x : QuarticBase) :
    (quarticBaseNormalizer x : K) = quarticNormalizer x := rfl



/-- A root of the explicit sextic in the fixed field.  The normalizer sends
this root to its quadratic conjugate over the cubic subfield. -/
theorem sextic_root_in_quarticBase :
    ∃ θ : QuarticBase, aeval θ (polynomial sexticCoefficients) = 0 ∧
      quarticBaseNormalizer θ = 1 - θ := by
  let w := originalToReduced.symm (ev sexticRootImage)
  have hw : quarticGenerator w = w := by
    change originalToReduced.symm (reducedQuarticGenerator (originalToReduced w)) = w
    rw [show originalToReduced w = ev sexticRootImage from
      originalToReduced.apply_symm_apply _]
    change originalToReduced.symm (a (ev sexticRootImage)) =
      originalToReduced.symm (ev sexticRootImage)
    rw [a, substitution_eval, sextic_fixed_check]
  have hwM : w ∈ QuarticBase := by
    apply (IntermediateField.mem_fixedField_iff _ _).2
    have hle : Subgroup.zpowers quarticGenerator ≤ MulAction.stabilizer (K ≃ₐ[ℚ] K) w :=
      Subgroup.zpowers_le.mpr hw
    exact fun g hg => hle hg
  let θ : QuarticBase := ⟨w, hwM⟩
  have hθ : aeval θ (polynomial sexticCoefficients) = 0 := by
    apply (algebraMap QuarticBase K).injective
    rw [← aeval_algebraMap_apply K, map_zero]
    apply originalToReduced.injective
    rw [← aeval_algHom_apply, map_zero]
    change aeval (originalToReduced w) (polynomial sexticCoefficients) = 0
    rw [show originalToReduced w = ev sexticRootImage from originalToReduced.apply_symm_apply _,
      ← ev_comp, sextic_root_check]
    simp [ev, polynomial]
  have hn : quarticBaseNormalizer θ = 1 - θ := by
    apply Subtype.ext
    change quarticNormalizer w = 1 - w
    change originalToReduced.symm (reducedQuarticNormalizer (originalToReduced w)) = 1 - w
    rw [show originalToReduced w = ev sexticRootImage from originalToReduced.apply_symm_apply _]
    change originalToReduced.symm (b (ev sexticRootImage)) =
      1 - originalToReduced.symm (ev sexticRootImage)
    rw [b, substitution_eval, sextic_normalizer_check]
    simp [ev, polynomial_add, polynomial_scale, polynomial, sub_eq_add_neg]
  exact ⟨θ, hθ, hn⟩

end
end MO404462Q1
