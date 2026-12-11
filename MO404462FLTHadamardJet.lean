import MO404462FLTHadamard
import MO404462NormalSeries

namespace MO404462Q1

open Complex Filter Set
open scoped Topology

noncomputable section

private theorem regularized_pole_bound {z w : ℂ}
    (hz : z ∈ Metric.ball (2 : ℂ) (1 / 2)) (hw : w.re < 1) (hn : w ≠ 0) :
    ‖(z - w)⁻¹ + w⁻¹‖ ≤ 21 * (Complex.normSq w)⁻¹ := by
  have hz' : ‖z - 2‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hnorm : ‖z‖ ≤ 3 := by
    have h := norm_add_le (z - 2) (2 : ℂ)
    rw [sub_add_cancel] at h
    norm_num at h
    linarith
  have hd : 1 / 2 ≤ ‖z - w‖ := by
    have h := Complex.abs_re_le_norm (z - 2)
    have h' := Complex.re_le_norm (z - w)
    simp only [Complex.sub_re, Complex.re_ofNat] at h h'
    linarith [neg_abs_le (z.re - 2)]
  have hd0 : z - w ≠ 0 := fun he => by rw [he, norm_zero] at hd; norm_num at hd
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hn
  have hcmp : ‖w‖ ≤ 7 * ‖z - w‖ := by
    have h := norm_sub_le z (z - w)
    rw [sub_sub_cancel] at h
    linarith
  rw [show (z-w)⁻¹ + w⁻¹ = z * ((z-w) * w)⁻¹ by field_simp; ring,
    norm_mul, norm_inv, norm_mul, Complex.normSq_eq_norm_sq, ← div_eq_mul_inv, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos (by linarith) hnw) (sq_pos_of_pos hnw)).mpr
  calc
    ‖z‖ * ‖w‖ ^ 2 ≤ 3 * (‖w‖ * (7 * ‖z - w‖)) := by
      rw [pow_two]
      gcongr
    _ = 21 * (‖z - w‖ * ‖w‖) := by ring

/-- Normal convergence near 2 permits every positive derivative of the
genus-one series to be taken term by term. -/
theorem hadamard_derivatives_native {F : ℂ → ℂ} {B : ℂ} {ρ : ℕ → ℂ}
    (hρ : ∀ j, ρ j ≠ 0 ∧ (ρ j).re < 1)
    (hS : Summable fun j => (Complex.normSq (ρ j))⁻¹)
    (h : ∀ s : ℂ, (∀ j, s ≠ ρ j) →
      HasSum (fun j => (s - ρ j)⁻¹ + (ρ j)⁻¹) (logDeriv F s - B))
    (k : ℕ) :
    HasSum (fun j => iteratedDeriv (k+1) (fun s => (s - ρ j)⁻¹) 2)
      (iteratedDeriv (k+1) (logDeriv F) 2) := by
  let U := Metric.ball (2 : ℂ) (1 / 2)
  let f (j : ℕ) (s : ℂ) := (s - ρ j)⁻¹ + (ρ j)⁻¹
  have haway (s : ℂ) (hs : s ∈ U) (j : ℕ) : s ≠ ρ j := by
    intro he
    have hd : ‖s - 2‖ < 1 / 2 := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hs
    have ha := Complex.abs_re_le_norm (s - 2)
    simp only [Complex.sub_re, Complex.re_ofNat] at ha
    linarith [neg_abs_le (s.re - 2), he ▸ (hρ j).2]
  have ha (j : ℕ) : AnalyticOnNhd ℂ (f j) U := fun z hz =>
    (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr (haway z hz j))).add analyticAt_const)
  have hb (j : ℕ) (z : ℂ) (hz : z ∈ U) : ‖f j z‖ ≤ 21 * (Complex.normSq (ρ j))⁻¹ :=
    regularized_pole_bound hz (hρ j).2 (hρ j).1
  have hu := (tendstoUniformlyOn_tsum (s := U) (hS.mul_left 21) hb).tendstoLocallyUniformlyOn
  have ht := hasSum_iteratedDeriv_of_locallyUniform Metric.isOpen_ball ha
    (hu.congr_right fun z hz => (h z (haway z hz)).tsum_eq)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) (k+1)
  simpa only [f, iteratedDeriv_succ', deriv_add_const', deriv_sub_const_fun] using ht

private theorem completed_properties {K : Type} [Field K] [NumberField K] {F : ℂ → ℂ}
    (hF : Differentiable ℂ F)
    (hZ : OMA.S_mo_404462.IsDedekindZetaContinuation K (zetaOfCompletion K F)) :
    (∀ s, F (1-s) = F s) ∧ F 0 ≠ 0 ∧ F 1 ≠ 0 ∧
      ∀ s : ℂ, 1 < s.re → F s ≠ 0 := by
  obtain ⟨G, hG, href, h0, h1, _, hdir, hZG⟩ := exists_poleCleared_zeta_native K
  have hnear : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have heq : F = G := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hF.analyticAt z) (fun z _ => hG.analyticAt z)
    filter_upwards [hnear] with s hs
    have hs0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hh := continuation_eqOn K hZ hZG (show s ∈ ({1}ᶜ : Set ℂ) from hs1)
    have hrec : reciprocalGammaFactor K s ≠ 0 := left_ne_zero_of_mul
      ((reciprocalGammaFactor_mul_gammaFactor K (zero_lt_one.trans hs)).trans_ne one_ne_zero)
    rw [zetaOfCompletion_eq K hs0, zetaOfCompletion_eq K hs0] at hh
    exact mul_left_cancel₀ hrec ((div_left_inj' (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))).mp hh)
  subst G
  refine ⟨href, h0, h1, ?_⟩
  intro s hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hg : gammaFactor K s ≠ 0 := right_ne_zero_of_mul
    ((reciprocalGammaFactor_mul_gammaFactor K (zero_lt_one.trans hs)).trans_ne one_ne_zero)
  rw [hdir s hs, (dedekindZeta_prime_product_native K s hs).2.2]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos (zero_lt_one.trans hs))
    (sub_ne_zero.mpr hs1)) hg) (Complex.exp_ne_zero _)

/-- The fifth-order test function summed over the actual zero divisor,
including the unregularized real first term obtained from reflection. -/
theorem exists_hadamard_jet_native (K : Type) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      OMA.S_mo_404462.IsDedekindZetaContinuation K (zetaOfCompletion K F) ∧
      (∀ s, F (1-s) = F s) ∧ (∀ s : ℂ, 1 < s.re → F s ≠ 0) ∧
      HasSum (fun z : ℂ => (multiplicity F z : ℝ) * (zeroTerm z).re) (jet (logDeriv F)).re := by
  obtain ⟨F, B, ρ, hF, hZ, hstrip, hs, hcount, hser, hw⟩ := exists_counted_hadamard_native K
  obtain ⟨href, h0, h1, hright⟩ := completed_properties hF hZ
  refine ⟨F, hF, hZ, href, hright, ?_⟩
  have hbaseS : Summable (fun j => ((ρ j)⁻¹).re) := by
    apply Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hs
    · rw [Complex.inv_re]
      exact div_nonneg (hstrip j).2.1.le (Complex.normSq_nonneg _)
    · rw [Complex.inv_re, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Complex.normSq_nonneg _)) (hstrip j).2.2.le
  have hbase := hbaseS.hasSum.tsum_fiberwise ρ
  have hbase' : HasSum (fun z : ℂ => (multiplicity F z : ℝ) * z⁻¹.re)
      (∑' j, ((ρ j)⁻¹).re) := by
    apply hbase.congr_fun
    intro z
    have hz (j : ρ ⁻¹' {z}) : ρ j.val = z := j.property
    simp only [hz, tsum_const, nsmul_eq_mul]
    exact congrArg (fun n : ℕ => (n : ℝ) * z⁻¹.re) (hcount z).symm
  have hB : logDeriv F 0 = B := by
    have hh := hw 0 h0
    simp only [zero_sub, inv_neg, neg_add_cancel, mul_zero] at hh
    exact sub_eq_zero.mp (hh.unique (hasSum_zero (α := ℂ) (β := ℂ)))
  have hr (s : ℂ) (hz : F s ≠ 0) :
      HasSum (fun z : ℂ => (multiplicity F z : ℝ) * (((s-z)⁻¹).re + z⁻¹.re))
        ((logDeriv F s).re - (logDeriv F 0).re) := by
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.add_re, Complex.sub_re, hB] using Complex.reCLM.hasSum (hw s hz)
  have hd : logDeriv F 1 = -logDeriv F 0 := by
    have he : (fun s => F (1 - s)) = F := funext href
    have hh := congrFun (congrArg (deriv : (ℂ → ℂ) → ℂ → ℂ) he) 1
    rw [show deriv (fun s : ℂ => F (1 - s)) 1 = -deriv F 0 by
      have ha := (hF.differentiableAt.hasDerivAt.comp 1
        ((hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ))).deriv
      simpa [Function.comp_def] using ha] at hh
    simp only [logDeriv_apply]
    rw [← hh, show F 1 = F 0 by simpa using (href 0), neg_div]
  have hfirst := hasSum_hadamard_first (multiplicity F) _ (logDeriv F 0).re (logDeriv F 2).re
    (multiplicity_reflect href) hbase'
    (by convert hr 1 h1 using 1; rw [hd, Complex.neg_re]; ring) (hr 2 (hright 2 (by norm_num)))
  have hj := hasSum_jet_re (f := fun z s => (multiplicity F z : ℂ) * (s-z)⁻¹) (g := logDeriv F) (by
    intro n _
    cases n with
    | zero => simpa [iteratedDeriv_zero] using hfirst
    | succ k =>
      have hnon (j : ℕ) : ρ j ≠ 0 := Complex.ne_zero_of_re_pos (hstrip j).2.1
      have he := (hadamard_derivatives_native (F := F) (B := B) (ρ := ρ)
        (fun j => ⟨hnon j, (hstrip j).2.2⟩) hs hser k).tsum_fiberwise ρ
      apply (Complex.reCLM.hasSum he).congr_fun
      intro z
      have hz (j : ρ ⁻¹' {z}) : ρ j.val = z := j.property
      simp only [hz, tsum_const, nsmul_eq_mul, iteratedDeriv_const_mul_field]
      rw [show Nat.card (ρ ⁻¹' {z}) = multiplicity F z from hcount z]
      rfl)
  apply hj.congr_fun
  intro z
  have hscale : jet (fun s => (multiplicity F z : ℂ) * (s-z)⁻¹) =
      (multiplicity F z : ℂ) * jet (fun s => (s-z)⁻¹) := by
    simp only [jet, iteratedDeriv_const_mul_field]
    ring
  rw [hscale, jet_inv_sub, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

end
end MO404462Q1
