import MO404462ResultantCertificate
import MO404462DiscriminantDivisibility
import MO404462OcticGenerators
import MO404462Field

/-! Exact polynomial discriminants for the four power bases in the
discriminant comparison. -/

namespace MO404462Q1

open Polynomial PolynomialCertificate OMA.S_mo_404462 Mo404462.FiniteSplitting

private def derivativeFrom : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, a :: as => ((k : ℚ) * a) :: derivativeFrom (k + 1) as

private def derivativeCoeffs (v : List ℚ) : List ℚ := derivativeFrom 1 v.tail

private theorem coeff_derivativeFrom (k n : ℕ) (v : List ℚ) :
    (polynomial (derivativeFrom k v)).coeff n = v[n]?.getD 0 * ((k+n : ℕ) : ℚ) := by
  induction v generalizing k n with
  | nil => simp [derivativeFrom, polynomial]
  | cons a as ih =>
    cases n with
    | zero => simp [derivativeFrom, polynomial, mul_comm]
    | succ n =>
      simp only [derivativeFrom, polynomial, coeff_add, coeff_C, Nat.succ_ne_zero,
        ↓reduceIte, coeff_X_mul, zero_add, ih, List.getElem?_cons_succ]
      push_cast
      ring

private theorem polynomial_derivativeCoeffs (v : List ℚ) :
    polynomial (derivativeCoeffs v) = (polynomial v).derivative := by
  ext n
  simp only [derivativeCoeffs, coeff_derivativeFrom, coeff_derivative]
  rw [polynomial_coeff]
  have ht : v.tail[n]?.getD 0 = v[n+1]?.getD 0 := by cases v <;> rfl
  rw [ht]
  push_cast
  ring

private theorem signed_discr_of_resultant (fuel : ℕ) (v : List ℚ) (a : ℚ)
    (hm : (polynomial v).Monic) (hp : 0 < (polynomial v).natDegree)
    (h : resultantCoeffs fuel v (derivativeCoeffs v) = some a) :
    (-1) ^ ((polynomial v).natDegree * ((polynomial v).natDegree - 1) / 2) *
      (polynomial v).discr = a := by
  have he := resultantCoeffs_spec _ _ _ _ h
  rw [polynomial_derivativeCoeffs, natDegree_derivative, resultant_deriv
    (natDegree_pos_iff_degree_pos.mp hp), hm.leadingCoeff, mul_one] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem discr_targetPolynomial :
    definingPolynomial.discr = (primitiveOrderDiscriminant : ℚ) := by
  have hm : definingPolynomial.Monic := by unfold definingPolynomial; monicity!
  have he := signed_discr_of_resultant 26 targetCoefficients (primitiveOrderDiscriminant : ℚ)
    (polynomial_targetCoefficients.symm ▸ hm)
    (by rw [polynomial_targetCoefficients, definingPolynomial_natDegree]; decide)
    (by decide +kernel)
  rw [polynomial_targetCoefficients, definingPolynomial_natDegree] at he
  norm_num at he
  exact he

theorem discr_cubicPolynomial : (cubic : ℚ[X]).discr = 163^2 := by
  have hm : (cubic : ℚ[X]).Monic := by unfold cubic; monicity!
  have hd : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!
  have he := signed_discr_of_resultant 5 cubicCoefficients (-(163^2) : ℚ)
    (polynomial_cubicCoefficients.symm ▸ hm)
    (by rw [polynomial_cubicCoefficients, hd]; decide)
    (by decide +kernel)
  rw [polynomial_cubicCoefficients, hd] at he
  norm_num at he
  exact he

set_option maxRecDepth 3000 in
theorem discr_octicPolynomial : (octic : ℚ[X]).discr = 2^8 * 163^4 := by
  have hm : (octic : ℚ[X]).Monic := by unfold octic; monicity!
  have hd : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have he := signed_discr_of_resultant 10 octicCoefficients (2^8 * 163^4 : ℚ)
    (polynomial_octicCoefficients.symm ▸ hm)
    (by rw [polynomial_octicCoefficients, hd]; decide)
    (by decide +kernel)
  rw [polynomial_octicCoefficients, hd] at he
  norm_num at he ⊢
  exact he

set_option maxRecDepth 3000 in
theorem discr_gPolynomial : (gInt.map (Int.castRingHom ℚ)).discr = 3^2 * 163^4 := by
  have hm := gInt_monic.map (Int.castRingHom ℚ)
  have hd := (gInt_monic.natDegree_map (Int.castRingHom ℚ)).trans gInt_natDegree
  have he := signed_discr_of_resultant 10 gCoefficients (3^2 * 163^4 : ℚ)
    (polynomial_g.symm ▸ hm)
    (by rw [polynomial_g, hd]; decide)
    (by decide +kernel)
  rw [polynomial_g, hd] at he
  norm_num at he ⊢
  exact he

end MO404462Q1
