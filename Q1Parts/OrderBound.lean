import Q1Parts.Arithmetic
import MO404462FLTHadamardJet
import MO404462FLTEulerJet
import MO404462FLTGamma

/-! The arithmetic inputs and the Hadamard–Euler certificate bound the central order. -/

namespace Q1Parts

open NumberField MO404462Final OMA.S_mo_404462 MO404462Q1 Filter
open scoped NumberField Topology

local instance : Fact (Irreducible definingPolynomial) := ⟨irreducible⟩
private abbrev K := AdjoinRoot definingPolynomial

theorem orderBound {Z : ℂ → ℂ} (hZ : IsDedekindZetaContinuation K Z) :
    analyticOrderAt Z (1 / 2) = 0 ∨ analyticOrderAt Z (1 / 2) = 2 := by
  obtain ⟨⟨hr, hc⟩, hDisc, ⟨P₂, hP₂, _⟩, ⟨P₃, hP₃, _⟩⟩ := arithmetic
  obtain ⟨F, hF, hZF, href, hright, hHad⟩ := exists_hadamard_jet_native K
  have hArch := jet_completionMultiplier_eq_arch K hDisc hr hc
  have h₂ : F 2 ≠ 0 := hright 2 (by norm_num)
  have hb := center_bound_of_expansions hF href hright P₂ P₃ hP₂ hP₃ hHad
    (euler_completion_hasSum hF h₂ hArch (euler_jet_native K hZF))
  let m := multiplicity F center
  have hm : analyticOrderAt F center = (m : ℕ∞) := analyticOrderAt_eq_multiplicity hF h₂ center
  have hlt : m < 4 := order_lt_four m hb
  have he := order_even_of_reflection (hF.analyticAt center) hm
    (Eventually.of_forall fun s => (href s).symm)
  have hg : Z =ᶠ[𝓝 center] zetaOfCompletion K F := by
    filter_upwards [eventually_ne_nhds (show center ≠ (1 : ℂ) by norm_num [center])] with s hs
    exact continuation_eqOn K hZ hZF hs
  change analyticOrderAt Z center = 0 ∨ analyticOrderAt Z center = 2
  rw [analyticOrderAt_congr hg, zetaOfCompletion_order K hF, hm]
  obtain ⟨k, hk⟩ := he
  rcases (show m = 0 ∨ m = 2 by omega) with h | h <;> simp [h]

end Q1Parts
