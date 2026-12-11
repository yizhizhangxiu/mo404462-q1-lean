import MO404462Subfields
import MO404462Inclusions
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-! Irreducibility and the archimedean signature of the target field. -/

open Polynomial OMA.S_mo_404462 NumberField NumberField.InfinitePlace

namespace MO404462Q1

noncomputable section

theorem definingPolynomial_natDegree : definingPolynomial.natDegree = 24 := by
  unfold definingPolynomial
  compute_degree!

theorem polynomial_cubicCoefficients :
    PolynomialCertificate.polynomial cubicCoefficients = (cubic : ℚ[X]) := by
  simp only [PolynomialCertificate.polynomial, cubicCoefficients, cubic, map_neg, map_one,
    map_ofNat]
  ring

theorem polynomial_octicCoefficients :
    PolynomialCertificate.polynomial octicCoefficients = (octic : ℚ[X]) := by
  simp only [PolynomialCertificate.polynomial, octicCoefficients, octic, map_zero, map_one,
    map_ofNat]
  ring

theorem definingPolynomial_irreducible : Irreducible definingPolynomial := by
  have hf0 : definingPolynomial ≠ 0 := by
    intro h
    have hd := definingPolynomial_natDegree
    simp [h] at hd
  obtain ⟨r, hr, hd⟩ := exists_irreducible_of_natDegree_pos
    (show 0 < definingPolynomial.natDegree by rw [definingPolynomial_natDegree]; decide)
  let : Fact (Irreducible r) := ⟨hr⟩
  have hα : aeval (AdjoinRoot.root r) definingPolynomial = 0 := by
    exact aeval_adjoinRoot_of_dvd hd
  obtain ⟨x, hx⟩ := cubic_root_of_target_root hα
  obtain ⟨y, hy⟩ := octic_root_of_target_root hα
  rw [polynomial_cubicCoefficients] at hx
  rw [polynomial_octicCoefficients] at hy
  have h₃ : (cubic : ℚ[X]).natDegree = 3 := by unfold cubic; compute_degree!
  have h₈ : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have hfin : Module.finrank ℚ (AdjoinRoot r) = r.natDegree :=
    finrank_quotient_span_eq_natDegree
  have hd₃ := degree_dvd_of_root cubic_irreducible hx
  have hd₈ := degree_dvd_of_root octic_irreducible hy
  rw [h₃, hfin] at hd₃
  rw [h₈, hfin] at hd₈
  have h24 : 24 ∣ r.natDegree := (show Nat.Coprime 3 8 by decide).mul_dvd_of_dvd_of_dvd hd₃ hd₈
  have hge := Nat.le_of_dvd hr.natDegree_pos h24
  exact (associated_of_dvd_of_natDegree_le hd hf0
    (by rwa [definingPolynomial_natDegree])).irreducible hr

theorem definingPolynomial_no_real_root (x : ℝ) : aeval x definingPolynomial ≠ 0 := by
  intro hx
  obtain ⟨y, hy⟩ := octic_root_of_target_root hx
  rw [polynomial_octicCoefficients] at hy
  exact octic_no_real_root y hy

/-- The target field is totally imaginary with twelve complex places. -/
theorem definingPolynomial_signature (hirr : Irreducible definingPolynomial) :
    letI : Fact (Irreducible definingPolynomial) := ⟨hirr⟩
    nrRealPlaces (AdjoinRoot definingPolynomial) = 0 ∧
      nrComplexPlaces (AdjoinRoot definingPolynomial) = 12 := by
  let : Fact (Irreducible definingPolynomial) := ⟨hirr⟩
  let K := AdjoinRoot definingPolynomial
  change nrRealPlaces K = 0 ∧ nrComplexPlaces K = 12
  have hr : nrRealPlaces K = 0 := by
    classical
    rw [← card_real_embeddings, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨φ, hφ⟩ => ?_⟩
    let e := hφ.embedding.toRatAlgHom
    let x : K := AdjoinRoot.root definingPolynomial
    have hx : aeval x definingPolynomial = 0 := aeval_adjoinRoot_of_dvd dvd_rfl
    exact definingPolynomial_no_real_root (e x) (by rw [aeval_algHom_apply, hx, map_zero])
  refine ⟨hr, ?_⟩
  have hfin : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  have hcard := card_add_two_mul_card_eq_rank K
  omega

end
end MO404462Q1
