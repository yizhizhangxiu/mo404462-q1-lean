import MO404462PolynomialDiscriminants
import MO404462PowerBasisDiscriminant
import MO404462TensorDiscriminant
import MO404462RootTensor
import MO404462TargetSplitting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! The field discriminant follows from the three integral families and the
discriminant tower formula for the cubic subfield. -/

namespace MO404462Q1

open Polynomial NumberField TensorProduct OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField TensorProduct

noncomputable section

private theorem discr_adjoinRoot_powerFamily {f : ℚ[X]} [Fact (Irreducible f)]
    (hm : f.Monic) :
    Algebra.discr ℚ (fun i : Fin f.natDegree => (AdjoinRoot.root f) ^ (i : ℕ)) = f.discr := by
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  have hp := discr_powerBasis_eq_polynomial_discr pb
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm] at hp
  change Algebra.discr ℚ (AdjoinRoot.powerBasisAux hm.ne_zero) = f.discr at hp
  simpa only [AdjoinRoot.powerBasisAux, Module.Basis.coe_mk] using hp

private theorem intCast_discr_integralPowers {f : ℚ[X]} [Fact (Irreducible f)]
    (hm : f.Monic) (a : 𝓞 (AdjoinRoot f))
    (ha : algebraMap (𝓞 (AdjoinRoot f)) (AdjoinRoot f) a = AdjoinRoot.root f) :
    (Algebra.discr ℤ (fun i : Fin f.natDegree => a ^ (i : ℕ)) : ℚ) = f.discr := by
  rw [intCast_discr_integralFamily]
  simp only [map_pow, ha]
  exact discr_adjoinRoot_powerFamily hm

private theorem intCast_discr_productPowers {K : Type*} [Field K] [NumberField K]
    {f g : ℚ[X]} [Fact (Irreducible f)] [Fact (Irreducible g)]
    (hf : f.Monic) (hg : g.Monic)
    (hcop : Nat.Coprime f.natDegree g.natDegree)
    (hd : Module.finrank ℚ K = f.natDegree * g.natDegree)
    (a b : 𝓞 K) (ha : aeval (algebraMap (𝓞 K) K a) f = 0)
    (hb : aeval (algebraMap (𝓞 K) K b) g = 0) :
    (Algebra.discr ℤ (fun i : Fin f.natDegree × Fin g.natDegree =>
      a ^ (i.1 : ℕ) * b ^ (i.2 : ℕ)) : ℚ) =
      f.discr ^ g.natDegree * g.discr ^ f.natDegree := by
  let P := AdjoinRoot.powerBasisAux hf.ne_zero
  let Q := AdjoinRoot.powerBasisAux hg.ne_zero
  let e := tensorEquivOfRoots ha hb hcop hd
  have he : (fun i : Fin f.natDegree × Fin g.natDegree =>
      algebraMap (𝓞 K) K (a ^ (i.1 : ℕ) * b ^ (i.2 : ℕ))) =
      e ∘ (P.tensorProduct Q) := by
    funext i
    change _ = e ((P.tensorProduct Q) i)
    rw [Module.Basis.tensorProduct_apply']
    have hP : P i.1 = (AdjoinRoot.root f) ^ (i.1 : ℕ) := by simp [P, AdjoinRoot.powerBasisAux]
    have hQ : Q i.2 = (AdjoinRoot.root g) ^ (i.2 : ℕ) := by simp [Q, AdjoinRoot.powerBasisAux]
    rw [hP, hQ]
    change _ = tensorEquivOfRoots ha hb hcop hd (_ ⊗ₜ _)
    rw [tensorEquivOfRoots_tmul]
    simp only [map_mul, map_pow]
    have hpa := AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) _ ha
    have hqb := AdjoinRoot.liftAlgHom_root g (Algebra.ofId ℚ K) _ hb
    rw [show rootLift f _ ha (AdjoinRoot.root f) = _ from hpa,
      show rootLift g _ hb (AdjoinRoot.root g) = _ from hqb]
  rw [intCast_discr_integralFamily, he, ← Algebra.discr_eq_discr_of_algEquiv]
  have hP : Algebra.discr ℚ P = f.discr := by
    simpa only [P, AdjoinRoot.powerBasisAux, Module.Basis.coe_mk] using discr_adjoinRoot_powerFamily hf
  have hQ : Algebra.discr ℚ Q = g.discr := by
    simpa only [Q, AdjoinRoot.powerBasisAux, Module.Basis.coe_mk] using discr_adjoinRoot_powerFamily hg
  calc
    _ = Algebra.discr ℚ P ^ Fintype.card (Fin g.natDegree) *
        Algebra.discr ℚ Q ^ Fintype.card (Fin f.natDegree) := discr_tensorProduct P Q
    _ = _ := by rw [hP, hQ, Fintype.card_fin, Fintype.card_fin]

theorem integral_adjoinRoot {p : ℤ[X]} (hp : p.Monic) {f : ℚ[X]}
    (hmap : p.map (Int.castRingHom ℚ) = f) :
    IsIntegral ℤ (AdjoinRoot.root f) := by
  refine ⟨p, hp, ?_⟩
  change aeval (AdjoinRoot.root f) p = 0
  rw [← aeval_map_algebraMap ℚ (AdjoinRoot.root f) p]
  change aeval (AdjoinRoot.root f) (p.map (Int.castRingHom ℚ)) = 0
  rw [hmap]
  exact aeval_adjoinRoot_of_dvd dvd_rfl

private def targetIntPolynomial : ℤ[X] :=
  X^24 + 3*X^23 - 2*X^22 - 43*X^21 + 81*X^20 + 1579*X^19 + 2434*X^18 -
    5192*X^17 + 4678*X^16 - 41425*X^15 + 423527*X^14 + 1352722*X^13 +
    5199537*X^12 - 13364304*X^11 - 138065100*X^10 + 228783352*X^9 +
    1254448448*X^8 - 3179566016*X^7 + 4205123840*X^6 + 139822208*X^5 -
    31439415040*X^4 + 28607489536*X^3 + 330701977600*X^2 -
    807251576832*X + 635017424896

private theorem targetIntPolynomial_map : targetIntPolynomial.map (Int.castRingHom ℚ) =
    definingPolynomial := by
  simp [targetIntPolynomial, definingPolynomial]

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Irreducible (cubic : ℚ[X])) := ⟨cubic_irreducible⟩
local instance : Fact (Irreducible (octic : ℚ[X])) := ⟨octic_irreducible⟩
local instance : Fact (Irreducible (gInt.map (Int.castRingHom ℚ))) := ⟨g_rat_irreducible⟩

private abbrev K := AdjoinRoot definingPolynomial
private abbrev CubicField := AdjoinRoot (cubic : ℚ[X])

private theorem K_finrank : Module.finrank ℚ K = 24 :=
  finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree

private theorem cubic_degree : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!

private theorem cubic_finrank : Module.finrank ℚ CubicField = 3 :=
  finrank_quotient_span_eq_natDegree.trans cubic_degree

private theorem target_discr_upper : (discr K).natAbs ≤ 163^16 := by
  have hp : targetIntPolynomial.Monic := by unfold targetIntPolynomial; monicity!
  have hm : definingPolynomial.Monic := by unfold definingPolynomial; monicity!
  let a : 𝓞 K := ⟨AdjoinRoot.root definingPolynomial, integral_adjoinRoot hp targetIntPolynomial_map⟩
  let v : Fin definingPolynomial.natDegree → 𝓞 K := fun i => a ^ (i : ℕ)
  have hV : Algebra.discr ℤ v = primitiveOrderDiscriminant := by
    apply (Int.cast_injective (α := ℚ))
    exact (intCast_discr_integralPowers hm a rfl).trans discr_targetPolynomial
  obtain ⟨dv, hv⟩ := discr_integralFamily_eq_sq_mul (by simpa using K_finrank.trans definingPolynomial_natDegree.symm) v
  have hPrim : discr K ∣ primitiveOrderDiscriminant := by
    rw [← hV, hv]
    exact dvd_mul_left _ _
  obtain ⟨b, hb⟩ := target_cubic_root
  obtain ⟨x, hx⟩ := target_octic_root
  obtain ⟨y, hy⟩ := g_root_of_octic_root hx
  have hx' : aeval x (hInt.map (Int.castRingHom ℚ)) = 0 := octicInt_map_rat.symm ▸ hx
  obtain ⟨gRoot, hgr⟩ := integral_root_of_rat_root gInt_monic hy
  obtain ⟨hRoot, hhr⟩ := integral_root_of_rat_root hInt_monic hx'
  have hbr : aeval (algebraMap (𝓞 K) K b) (cubic : ℚ[X]) = 0 := by
    have hh := aeval_algebraMap_apply K b (cubic : ℤ[X])
    rw [hb, map_zero] at hh
    rw [← aeval_map_algebraMap ℚ] at hh
    simpa [cubic] using hh
  have octic_degree : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have g_degree := (gInt_monic.natDegree_map (Int.castRingHom ℚ)).trans gInt_natDegree
  have hTwo : discr K ∣ orderDiscriminantAtTwo := by
    let f := (cubic : ℚ[X])
    let g := gInt.map (Int.castRingHom ℚ)
    have ha : aeval (algebraMap (𝓞 K) K gRoot) g = 0 := by
      rw [show g = gInt.map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap ℚ,
        aeval_algebraMap_apply K, hgr, map_zero]
    let w : Fin f.natDegree × Fin g.natDegree → 𝓞 K := fun i =>
      b ^ (i.1 : ℕ) * gRoot ^ (i.2 : ℕ)
    have hpq : f.natDegree * g.natDegree = 24 := by rw [cubic_degree, g_degree]
    have hw : Algebra.discr ℤ w = orderDiscriminantAtTwo := by
      apply (Int.cast_injective (α := ℚ))
      have ht := intCast_discr_productPowers (f := f) (g := g)
        (by unfold f cubic; monicity!) (gInt_monic.map _)
        (by rw [cubic_degree, g_degree]; decide) (K_finrank.trans hpq.symm) b gRoot hbr ha
      refine ht.trans ?_
      rw [cubic_degree, g_degree, discr_cubicPolynomial, discr_gPolynomial]
      norm_num [orderDiscriminantAtTwo]
    obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (by simpa using K_finrank.trans hpq.symm) w
    rw [← hw, h]
    exact dvd_mul_left _ _
  have hThree : discr K ∣ orderDiscriminantAtThree := by
    let f := (cubic : ℚ[X])
    let g := (octic : ℚ[X])
    have ha : aeval (algebraMap (𝓞 K) K hRoot) g = 0 := by
      rw [show g = hInt.map (algebraMap ℤ ℚ) from octicInt_map_rat.symm,
        aeval_map_algebraMap ℚ, aeval_algebraMap_apply K, hhr, map_zero]
    let w : Fin f.natDegree × Fin g.natDegree → 𝓞 K := fun i =>
      b ^ (i.1 : ℕ) * hRoot ^ (i.2 : ℕ)
    have hpq : f.natDegree * g.natDegree = 24 := by rw [cubic_degree, octic_degree]
    have hw : Algebra.discr ℤ w = orderDiscriminantAtThree := by
      apply (Int.cast_injective (α := ℚ))
      have ht := intCast_discr_productPowers (f := f) (g := g)
        (by unfold f cubic; monicity!) (by unfold g octic; monicity!)
        (by rw [cubic_degree, octic_degree]; decide) (K_finrank.trans hpq.symm) b hRoot hbr ha
      refine ht.trans ?_
      rw [cubic_degree, octic_degree, discr_cubicPolynomial, discr_octicPolynomial]
      norm_num [orderDiscriminantAtThree]
    obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (by simpa using K_finrank.trans hpq.symm) w
    rw [← hw, h]
    exact dvd_mul_left _ _
  have hd := Int.dvd_coe_gcd hPrim (Int.dvd_coe_gcd hTwo hThree)
  rw [gcd_order_discriminants] at hd
  exact Nat.le_of_dvd (by decide)
    (Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hd))

theorem cubic_discr_natAbs : (discr CubicField).natAbs = 163^2 := by
  have hmap : (cubic : ℤ[X]).map (Int.castRingHom ℚ) = cubic := by simp [cubic]
  have hm : (cubic : ℚ[X]).Monic := by unfold cubic; monicity!
  let a : 𝓞 CubicField := ⟨AdjoinRoot.root (cubic : ℚ[X]),
    integral_adjoinRoot (by unfold cubic; monicity!) hmap⟩
  let v : Fin (cubic : ℚ[X]).natDegree → 𝓞 CubicField := fun i => a ^ (i : ℕ)
  have hv : Algebra.discr ℤ v = 163^2 := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    exact (intCast_discr_integralPowers hm a rfl).trans discr_cubicPolynomial
  obtain ⟨d, h⟩ := discr_integralFamily_eq_sq_mul (by simpa [cubic_degree] using cubic_finrank) v
  have hh : (163 : ℕ)^2 = d.natAbs^2 * (discr CubicField).natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_mul, show (163 : ℤ).natAbs = 163 from rfl]
      using congrArg Int.natAbs (hv.symm.trans h)
  have hdiv : d.natAbs ∣ (163 : ℕ) := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [hh]
    exact dvd_mul_right _ _
  rcases (Nat.dvd_prime (by norm_num : (163 : ℕ).Prime)).mp hdiv with h₁ | h₁
  · rw [h₁, one_pow, one_mul] at hh
    exact hh.symm
  · rw [h₁] at hh
    have ha : (discr CubicField).natAbs = 1 := by norm_num at hh; omega
    have hp := abs_discr_gt_two (K := CubicField) (by rw [cubic_finrank]; decide)
    rw [← Int.natCast_natAbs, ha] at hp
    norm_num at hp

/-- The absolute discriminant of the specified degree-24 field. -/
theorem target_discriminant_abs : |discr K| = (163 : ℤ)^16 := by
  obtain ⟨b, hb⟩ := target_cubic_root
  have hbr : aeval (algebraMap (𝓞 K) K b) (cubic : ℚ[X]) = 0 := by
    have hh := aeval_algebraMap_apply K b (cubic : ℤ[X])
    rw [hb, map_zero] at hh
    rw [← aeval_map_algebraMap ℚ] at hh
    simpa [cubic] using hh
  let e : CubicField →ₐ[ℚ] K := rootLift (cubic : ℚ[X]) _ hbr
  let : Algebra CubicField K := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ CubicField K := IsScalarTower.of_algebraMap_eq (fun q => (e.commutes q).symm)
  have hh := Module.finrank_mul_finrank ℚ CubicField K
  rw [cubic_finrank, K_finrank] at hh
  have hrel : Module.finrank CubicField K = 8 := by omega
  have hdiv : 163^16 ∣ (discr K).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow CubicField (𝓞 CubicField)
      K (𝓞 K), cubic_discr_natAbs, hrel, ← pow_mul]
    exact dvd_mul_left _ _
  have hlow := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hdiv
  rw [← Int.natCast_natAbs, le_antisymm target_discr_upper hlow, Nat.cast_pow, Nat.cast_ofNat]

end
end MO404462Q1
