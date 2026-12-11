import MO404462FLTHadamardJet
import MO404462FLTEulerJet
import MO404462FLTGamma
import MO404462TargetSplitting
import MO404462TargetDiscriminant
import MO404462ResidueProduct
import Mathlib.FieldTheory.Finite.GaloisField

namespace MO404462Q1

open NumberField MO404462Final OMA.S_mo_404462 Filter
open scoped NumberField Topology

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev K := AdjoinRoot definingPolynomial

/-- On the problem's toolchain, every continuation of the specified ideal
series has central order zero or two. -/
theorem target_center_zero_or_two_native {Z : ℂ → ℂ} (hZ : IsDedekindZetaContinuation K Z) :
    analyticOrderAt Z center = 0 ∨ analyticOrderAt Z center = 2 := by
  obtain ⟨F, hF, hZF, href, hright, hHad⟩ := exists_hadamard_jet_native K
  obtain ⟨e₂⟩ := target_residue_product_two
  obtain ⟨e₃⟩ := target_residue_product_three
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P₂, hP₂⟩ := eight_of_residue_product 2 (by decide) e₂
  obtain ⟨P₃, hP₃⟩ := eight_of_residue_product 3 (by decide) e₃
  obtain ⟨hr, hc⟩ := definingPolynomial_signature definingPolynomial_irreducible
  have hArch := jet_completionMultiplier_eq_arch K target_discriminant_abs hr hc
  have h₂ : F 2 ≠ 0 := hright 2 (by norm_num)
  have hb := center_bound_of_expansions hF href hright P₂ P₃
    (fun i => (hP₂ i).trans (GaloisField.card 2 3 (by decide)))
    (fun i => (hP₃ i).trans (GaloisField.card 3 3 (by decide))) hHad
    (euler_completion_hasSum hF h₂ hArch (euler_jet_native K hZF))
  let m := multiplicity F center
  have hm : analyticOrderAt F center = (m : ℕ∞) := analyticOrderAt_eq_multiplicity hF h₂ center
  have hlt : m < 4 := order_lt_four m hb
  have he := order_even_of_reflection (hF.analyticAt center) hm
    (Eventually.of_forall fun s => (href s).symm)
  have hg : Z =ᶠ[𝓝 center] zetaOfCompletion K F := by
    filter_upwards [eventually_ne_nhds (show center ≠ (1 : ℂ) by norm_num [center])] with s hs
    exact continuation_eqOn K hZ hZF hs
  rw [analyticOrderAt_congr hg, zetaOfCompletion_order K hF, hm]
  obtain ⟨k, hk⟩ := he
  rcases (show m = 0 ∨ m = 2 by omega) with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

theorem target_of_vanishing_native {Z : ℂ → ℂ} (hZ : IsDedekindZetaContinuation K Z)
    (hz : Z (1/2) = 0) : target := by
  have ha := hZ.1 center (by norm_num [center])
  have horder : analyticOrderAt Z center = 2 := (target_center_zero_or_two_native hZ).resolve_left
    (ha.analyticOrderAt_ne_zero.mpr hz)
  exact ⟨definingPolynomial_irreducible, Z, hZ, double_zero_derivatives ha horder⟩

end
end MO404462Q1
