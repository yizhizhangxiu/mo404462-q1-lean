import MO404462FLTArtinFactor
import MO404462FLTHeckeCenter

namespace MO404462Q1

open NumberField OMA.S_mo_404462 Filter Set
open scoped NumberField Classical Topology

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev K24 := AdjoinRoot definingPolynomial

/-- For any of the ideal-series continuations allowed by the problem,
the right-half-plane factorization continues across the critical strip.
Removing the six real gamma factors preserves the forced central zero. -/
theorem quartic_factorization_center_of_completion_native
    {Z T Λ : ℂ → ℂ} (hZ : IsDedekindZetaContinuation K24 Z)
    (hT : IsDedekindZetaContinuation QuadraticFixedField T)
    (hΛ : Differentiable ℂ Λ)
    (hr : ∀ s : ℂ, 1 < s.re → Λ s = Complex.Gammaℝ (s + 1)^6 * quarticEuler quarticArtinPrimeValue s)
    (hc : Λ (1 / 2) = 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ L (1 / 2) = 0 ∧
      (∀ s : ℂ, 1 < s.re → L s = quarticEuler quarticArtinPrimeValue s) ∧
      EqOn Z (fun s => L s ^ 2 * T s) ({1}ᶜ : Set ℂ) ∧ Z (1 / 2) = 0 := by
  let L (s : ℂ) := Λ s * (Complex.Gammaℝ (s + 1))⁻¹ ^ 6
  have hL : Differentiable ℂ L := hΛ.mul
    ((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))).pow 6)
  have hl (s : ℂ) (hs : 1 < s.re) : L s = quarticEuler quarticArtinPrimeValue s := by
    have hg : Complex.Gammaℝ (s + 1) ^ 6 ≠ 0 := by
      refine pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
      simpa using (show 0 < s.re + 1 by linarith)
    dsimp [L]
    rw [hr s hs, inv_pow, mul_right_comm, mul_inv_cancel₀ hg, one_mul]
  have hfactor : EqOn Z (fun s => L s ^ 2 * T s) ({1}ᶜ : Set ℂ) := by
    apply hZ.1.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => ((hL.analyticAt z).pow 2).mul (hT.1 z hz))
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1).isPreconnected
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
    have hnear : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hnear] with s hs
    change Z s = L s ^ 2 * T s
    rw [hl s hs, (hZ.2 s hs).unique (hasSum_dedekindZeta_ideals K24 hs),
      (hT.2 s hs).unique (hasSum_dedekindZeta_ideals QuadraticFixedField hs),
      quartic_artin_square_native hs, mul_comm]
  have hz : L (1 / 2) = 0 := by simp only [L, hc, zero_mul]
  refine ⟨L, hL, hz, hl, hfactor, ?_⟩
  have he := hfactor (show (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  simpa only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] using he

/-- A central zero of the completed quartic product forces the original
ideal-series continuation to have positive, finite even order. -/
theorem target_positive_even_of_quartic_completion_native
    {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ)
    (hr : ∀ s : ℂ, 1 < s.re → Λ s = Complex.Gammaℝ (s + 1)^6 * quarticEuler quarticArtinPrimeValue s)
    (hc : Λ (1 / 2) = 0) :
    ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation K24 Z ∧
      ∃ m : ℕ, analyticOrderAt Z (1 / 2) = (m : ℕ∞) ∧ Even m ∧ 2 ≤ m := by
  obtain ⟨Z, hZ, m, hm, hmEven⟩ := exists_zeta_even_order_native K24
  obtain ⟨T, hT, _⟩ := exists_zeta_even_order_native QuadraticFixedField
  obtain ⟨_, _, _, _, _, hz⟩ := quartic_factorization_center_of_completion_native hZ hT hΛ hr hc
  have hn : m ≠ 0 := by
    intro he
    have hA := hZ.1 (1 / 2 : ℂ) (by norm_num)
    exact hA.analyticOrderAt_ne_zero.mpr hz (hm.trans (by rw [he]; rfl))
  refine ⟨Z, hZ, m, hm, hmEven, ?_⟩
  obtain ⟨k, hk⟩ := hmEven
  omega

end
end MO404462Q1
