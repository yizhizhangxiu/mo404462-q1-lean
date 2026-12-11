import MO404462Field
import MO404462DoubleOrders
import MO404462OcticGenerators
import MO404462SplitResidue

/-! The two integral orders give the actual residues of the Q1 field. -/

open Polynomial NumberField OMA.S_mo_404462 Mo404462.FiniteSplitting
open scoped NumberField

namespace MO404462Q1

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev K := AdjoinRoot definingPolynomial

private theorem cubic_int_monic : (cubic : ℤ[X]).Monic := by unfold cubic; monicity!

private theorem cubic_int_natDegree : (cubic : ℤ[X]).natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem target_cubic_root : ∃ a : 𝓞 K, aeval a (cubic : ℤ[X]) = 0 := by
  have hx : aeval (AdjoinRoot.root definingPolynomial) definingPolynomial = 0 :=
    aeval_adjoinRoot_of_dvd dvd_rfl
  obtain ⟨a, ha⟩ := cubic_root_of_target_root hx
  rw [polynomial_cubicCoefficients] at ha
  exact integral_root_of_rat_root cubic_int_monic (by simpa [cubic] using ha)

theorem target_octic_root : ∃ b : K, aeval b (octic : ℚ[X]) = 0 := by
  have hx : aeval (AdjoinRoot.root definingPolynomial) definingPolynomial = 0 :=
    aeval_adjoinRoot_of_dvd dvd_rfl
  obtain ⟨b, hb⟩ := octic_root_of_target_root hx
  rw [polynomial_octicCoefficients] at hb
  exact ⟨b, hb⟩

private theorem target_reduction (p : ℕ) [Fact p.Prime] {g : ℤ[X]}
    (hg : g.Monic) (hdegree : g.natDegree = 8)
    (hgQ : Irreducible (g.map (Int.castRingHom ℚ)))
    (hroot : ∃ b : 𝓞 K, aeval b g = 0)
    (hc : Irreducible (cubic : (ZMod p)[X]))
    (hd : g.map (Int.castRingHom (ZMod p)) ∣ X ^ (p ^ 3) - X) :
    Nonempty ((𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) ≃+* (Fin 8 → GaloisField p 3)) := by
  classical
  let cP := (cubic : ℤ[X]).map (Int.castRingHom (ZMod p))
  have hcP : cP = cubic := by simp [cP, cubic]
  let : Fact (Irreducible cP) := ⟨hcP.symm ▸ hc⟩
  let F := AdjoinRoot cP
  let : Fintype F := Fintype.ofEquiv _
    (AdjoinRoot.powerBasisAux' (cubic_int_monic.map (Int.castRingHom (ZMod p)))).equivFun.toEquiv.symm
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hfin : Module.finrank (ZMod p) F = 3 :=
    finrank_quotient_span_eq_natDegree.trans ((cubic_int_monic.natDegree_map _).trans cubic_int_natDegree)
  have hfcard : Fintype.card F = p ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hfin]
  let ef := GaloisField.algEquivGaloisFieldOfFintype (p := p) (n := 3) (K := F) hfcard
  have hdp : g.map (Int.castRingHom (ZMod p)) ∣ X ^ Fintype.card F - X := hfcard.symm ▸ hd
  have hpCard : p ∣ Fintype.card F := hfcard.symm ▸ dvd_pow_self p (by decide : 3 ≠ 0)
  let eprod := adjoinRootProductOfFiniteField (F := F) (hg.map (Int.castRingHom (ZMod p)))
    ((hg.natDegree_map _).trans hdegree) hpCard hdp
  let er := (doubleOrderReduction (cubic : ℤ[X]) g p).trans
    (eprod.trans (RingEquiv.piCongrRight fun _ => ef.toRingEquiv))
  obtain ⟨a, ha⟩ := target_cubic_root
  obtain ⟨b, hb⟩ := hroot
  let f := doubleOrderEmbedding cubic_int_monic hg
    (by simpa [cubic] using cubic_irreducible) hgQ
    (by rw [hdegree, cubic_int_natDegree]; decide) a b ha hb
  have hK : Module.finrank ℚ K = 24 :=
    finrank_quotient_span_eq_natDegree.trans definingPolynomial_natDegree
  exact ⟨residueProductOfOrder f.val f.property p (Fact.out : p.Prime).pos er
    (GaloisField.card p 3 (by decide)) hK⟩

theorem target_residue_product_two :
    Nonempty ((𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) ≃+* (Fin 8 → GaloisField 2 3)) := by
  obtain ⟨x, hx⟩ := target_octic_root
  obtain ⟨y, hy⟩ := g_root_of_octic_root hx
  have he := target_reduction 2 gInt_monic gInt_natDegree g_rat_irreducible
    (integral_root_of_rat_root gInt_monic hy) cubic_mod_two_irreducible gMod2_dvd_X_pow_sub_X
  exact he

theorem target_residue_product_three :
    Nonempty ((𝓞 K ⧸ Ideal.span {(3 : 𝓞 K)}) ≃+* (Fin 8 → GaloisField 3 3)) := by
  obtain ⟨x, hx⟩ := target_octic_root
  have hx' : aeval x (hInt.map (Int.castRingHom ℚ)) = 0 := octicInt_map_rat.symm ▸ hx
  have he := target_reduction 3 hInt_monic hInt_natDegree (octicInt_map_rat.symm ▸ octic_irreducible)
    (integral_root_of_rat_root hInt_monic hx') c_mod_three_irreducible hMod3_dvd_X_pow_sub_X
  exact he

/-- The polynomial ideal `(2)` is the product of eight distinct prime ideals
of absolute norm `2^3`. -/
theorem target_prime_factorization_two :
    ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ i, Ideal.absNorm (P i).asIdeal = 2 ^ 3) ∧
      (∏ i, (P i).asIdeal) = Ideal.span {(2 : 𝓞 K)} := by
  obtain ⟨e⟩ := target_residue_product_two
  simpa only [GaloisField.card 2 3 (by decide), Nat.cast_ofNat] using
    (factorization_of_residue_product 2 (by decide) e)

/-- The polynomial ideal `(3)` is the product of eight distinct prime ideals
of absolute norm `3^3`. -/
theorem target_prime_factorization_three :
    ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ i, Ideal.absNorm (P i).asIdeal = 3 ^ 3) ∧
      (∏ i, (P i).asIdeal) = Ideal.span {(3 : 𝓞 K)} := by
  obtain ⟨e⟩ := target_residue_product_three
  simpa only [GaloisField.card 3 3 (by decide), Nat.cast_ofNat] using
    (factorization_of_residue_product 3 (by decide) e)

end

end MO404462Q1
