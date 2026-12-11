import MO404462FiniteSplitting
import MO404462Inclusions

/-! The two integral generators of the octic field used at 2 and 3. -/

open Polynomial MO404462Q1.PolynomialCertificate
open Mo404462.FiniteSplitting

namespace MO404462Q1

noncomputable section

def gCoefficients : List ℚ := [2, -13, 36, -56, 54, -34, 16, -4, 1]

private def gInH : List ℚ := [1/2, 1, 0, 8, 0, 4, 0, 1/2]

private def hInG : List ℚ := [-1/3, -4, 17, -65/3, 50/3, -9, 7/3, -2/3]

theorem octicInt_map_rat : hInt.map (Int.castRingHom ℚ) = octic := by
  simp [hInt, octic]

private theorem polynomial_octic : polynomial octicCoefficients = (octic : ℚ[X]) := by
  simp only [octicCoefficients, polynomial, octic, map_zero, map_one, map_ofNat]
  ring

theorem polynomial_g : polynomial gCoefficients = gInt.map (Int.castRingHom ℚ) := by
  simp only [gCoefficients, polynomial, gInt, map_one, map_ofNat, map_neg,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  ring

theorem gInt_monic : gInt.Monic := by unfold gInt; monicity!

theorem hInt_monic : hInt.Monic := by unfold hInt; monicity!

theorem gInt_natDegree : gInt.natDegree = 8 := by unfold gInt; compute_degree!

theorem hInt_natDegree : hInt.natDegree = 8 := by unfold hInt; compute_degree!

theorem g_root_of_octic_root {A : Type*} [CommRing A] [Algebra ℚ A] {x : A}
    (hx : aeval x (octic : ℚ[X]) = 0) :
    ∃ y : A, aeval y (gInt.map (Int.castRingHom ℚ)) = 0 := by
  refine ⟨aeval x (polynomial gInH), ?_⟩
  rw [← polynomial_g]
  exact zero_of_composeMod (by decide +kernel : composeMod octicCoefficients gCoefficients gInH = [])
    (polynomial_octic.symm ▸ hx)

theorem g_rat_irreducible : Irreducible (gInt.map (Int.castRingHom ℚ)) := by
  let g := gInt.map (Int.castRingHom ℚ)
  have hg : g.Monic := gInt_monic.map _
  have hd : g.natDegree = 8 := (gInt_monic.natDegree_map _).trans gInt_natDegree
  obtain ⟨r, hr, hdiv⟩ := exists_irreducible_of_natDegree_pos
    (show 0 < g.natDegree by rw [hd]; decide)
  let : Fact (Irreducible r) := ⟨hr⟩
  have hx : aeval (AdjoinRoot.root r) (polynomial gCoefficients) = 0 :=
    polynomial_g.symm ▸ aeval_adjoinRoot_of_dvd hdiv
  have hy := zero_of_composeMod
    (by decide +kernel : composeMod gCoefficients octicCoefficients hInG = []) hx
  rw [polynomial_octic] at hy
  have h₈ : (octic : ℚ[X]).natDegree = 8 := by unfold octic; compute_degree!
  have hfin : Module.finrank ℚ (AdjoinRoot r) = r.natDegree :=
    finrank_quotient_span_eq_natDegree
  have hdiv₈ := degree_dvd_of_root octic_irreducible hy
  rw [h₈, hfin] at hdiv₈
  have hle := Nat.le_of_dvd hr.natDegree_pos hdiv₈
  exact (associated_of_dvd_of_natDegree_le hdiv hg.ne_zero (hd.trans_le hle)).irreducible hr

end

end MO404462Q1
