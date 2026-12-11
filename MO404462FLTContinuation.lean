import MO404462Bridge
import MO404462Field
import Theorems.Thm_NumberField_exists_completedDedekindZeta_package

/-! On the target toolchain, remove the poles of the upstream completed zeta,
recover the exact ideal-indexed continuation, and prove finite even central order. -/

namespace MO404462Q1

open Complex Filter NumberField Set MO404462Final OMA.S_mo_404462
open scoped NumberField Topology

noncomputable section

theorem exists_poleCleared_zeta_native (K : Type) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, F (1-s) = F s) ∧
      F 0 ≠ 0 ∧ F 1 ≠ 0 ∧
      (∃ C : ℝ, ∀ s : ℂ, 2 ≤ ‖s‖ → Real.log ‖F s‖ ≤ C * ‖s‖ * Real.log ‖s‖) ∧
      (∀ s : ℂ, 1 < s.re → F s = s * (s-1) * gammaFactor K s * dedekindZeta K s) ∧
      IsDedekindZetaContinuation K (zetaOfCompletion K F) := by
  obtain ⟨Λ, _, href, hright, ⟨F, hF, heq, hbound⟩, hend, _⟩ :=
    NumberField.exists_completedDedekindZeta_package K
  obtain ⟨h0, h1⟩ := hend F hF heq
  have hdir (s : ℂ) (hs : 1 < s.re) :
      F s = s * (s-1) * gammaFactor K s * dedekindZeta K s := by
    have hs0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [heq s hs0 hs1, hright s hs]
    unfold gammaFactor
    ring
  refine ⟨F, hF, ?_, h0, h1, hbound, hdir, isContinuation_zetaOfCompletion K hF hdir⟩
  have hd : Dense (({0}ᶜ : Set ℂ) ∩ {1}ᶜ) :=
    (dense_compl_singleton 0).inter_of_isOpen_right (dense_compl_singleton 1) isOpen_compl_singleton
  have hnear : EqOn (fun s : ℂ => F (1-s)) F (({0}ᶜ : Set ℂ) ∩ {1}ᶜ) := by
    intro s hs
    have hs0 : s ≠ 0 := hs.1
    have hs1 : s ≠ 1 := hs.2
    have hr0 : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hr1 : 1-s ≠ 1 := fun h => hs0 (by linear_combination -h)
    change F (1-s) = F s
    rw [heq (1-s) hr0 hr1, heq s hs0 hs1, href s hs0 hs1]
    ring
  have he := hnear.closure (hF.continuous.comp (continuous_const.sub continuous_id)) hF.continuous
  rw [hd.closure_eq] at he
  exact fun s => he (mem_univ s)

/-- This includes the continuation specified in Q1, for any number field
in the same universe as the concrete target. -/
theorem exists_zeta_even_order_native (K : Type) [Field K] [NumberField K] :
    ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation K Z ∧
      ∃ m : ℕ, analyticOrderAt Z center = (m : ℕ∞) ∧ Even m := by
  obtain ⟨F, hF, href, h0, _, _, _, hZ⟩ := exists_poleCleared_zeta_native K
  have hfin : analyticOrderAt F center ≠ ⊤ := by
    intro h
    exact h0 (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero
      MO404462Final.center hF.analyticAt).mp h) 0)
  let m := (analyticOrderAt F center).toNat
  have hm : analyticOrderAt F center = (m : ℕ∞) := (ENat.natCast_toNat hfin).symm
  refine ⟨zetaOfCompletion K F, hZ, m, (zetaOfCompletion_order K hF).trans hm, ?_⟩
  exact order_even_of_reflection (hF.analyticAt _) hm (Filter.Eventually.of_forall fun s => (href s).symm)

/-- The polynomial and the continuation in the original statement, with
unconditional parity and finiteness of its central order. -/
theorem target_exists_zeta_even_order_native :
    ∃ h : Irreducible definingPolynomial,
      letI : Fact (Irreducible definingPolynomial) := ⟨h⟩
      ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation (AdjoinRoot definingPolynomial) Z ∧
        ∃ m : ℕ, analyticOrderAt Z (1 / 2) = (m : ℕ∞) ∧ Even m := by
  refine ⟨definingPolynomial_irreducible, ?_⟩
  let : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
  exact exists_zeta_even_order_native (AdjoinRoot definingPolynomial)

end
end MO404462Q1

