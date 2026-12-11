import MO404462Arch
import MO404462Bridge
import MO404462NormalSeries
import Theorems.Thm_Complex_hasSum_one_div_add_one_sub_one_div_add_eq_digamma_add_eulerMascheroniConstant

open Complex Filter NumberField NumberField.InfinitePlace Set
open scoped NumberField Topology

namespace MO404462Q1

noncomputable section

private def gaussTerm (k : ℕ) (z : ℂ) := 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)

private theorem gauss_deriv_at_two (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => (-1 : ℂ)^(n+1) * (n.factorial : ℂ) / ((k : ℂ)+2)^(n+1))
      (iteratedDeriv n Complex.digamma 2) := by
  let U : Set ℂ := {z | 1 < z.re ∧ ‖z‖ < 3}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have h₂ : (2 : ℂ) ∈ U := by norm_num [U]
  have hden (k : ℕ) {z : ℂ} (hz : z ∈ U) : (k : ℝ) + 1 ≤ ‖(k : ℂ) + z‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simpa only [Complex.add_re, Complex.natCast_re, add_le_add_iff_left] using hz.1.le
  have hnz (k : ℕ) {z : ℂ} (hz : z ∈ U) : (k : ℂ) + z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden k hz))
  have hb (k : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖gaussTerm k z‖ ≤ 4 * (1 / ((k : ℝ)+1)^2) := by
    have hk : (k : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    have he : gaussTerm k z = (z-1) / (((k : ℂ)+1)*((k : ℂ)+z)) := by
      unfold gaussTerm
      field_simp [hk, hnz k hz]
      ring
    have hnum : ‖z-1‖ ≤ 4 := by
      have hh := norm_sub_le z (1 : ℂ)
      rw [norm_one] at hh
      linarith [hz.2]
    have hcast : ‖(k : ℂ)+1‖ = (k : ℝ)+1 := by
      rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    rw [he, norm_div, norm_mul, hcast, ← div_eq_mul_one_div, pow_two]
    gcongr
    exact hden k hz
  have hS₀ : Summable (fun n : ℕ => 1 / (n : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hS : Summable (fun k : ℕ => 4 * (1 / ((k : ℝ)+1)^2)) := by
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using
      (hS₀.comp_injective (i := fun k : ℕ => k+1) (fun _ _ he => Nat.add_right_cancel he)).mul_left 4
  have ha (k : ℕ) : AnalyticOnNhd ℂ (gaussTerm k) U := fun z hz =>
    analyticAt_const.sub (analyticAt_const.div (analyticAt_const.add analyticAt_id) (hnz k hz))
  have hu := (tendstoUniformlyOn_tsum (s := U) hS hb).tendstoLocallyUniformlyOn
  have hh := hasSum_iteratedDeriv_of_locallyUniform hU ha
    (hu.congr_right fun z hz =>
      (Complex.hasSum_one_div_add_one_sub_one_div_add_eq_digamma_add_eulerMascheroniConstant z
        (zero_lt_one.trans hz.1)).tsum_eq) h₂ n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [iteratedDeriv_succ', deriv_add_const', ← iteratedDeriv_succ'] at hh
  apply hh.congr_fun
  intro k
  have he : gaussTerm k = fun z : ℂ => -((z - (-(k : ℂ)))⁻¹) + 1 / ((k : ℂ)+1) := by
    funext z
    simp only [gaussTerm, one_div, sub_eq_add_neg, neg_neg, add_comm]
  rw [he, iteratedDeriv_succ', deriv_add_const', ← iteratedDeriv_succ', iteratedDeriv_fun_neg,
    iteratedDeriv_inv_sub_two]
  have hp : (-1 : ℤ) - ((m+1 : ℕ) : ℤ) = -((m+1+1 : ℕ) : ℤ) := by push_cast; ring
  rw [hp, zpow_neg, zpow_natCast, sub_neg_eq_add, add_comm (2 : ℂ), pow_succ (-1 : ℂ) (m+1),
    div_eq_mul_inv]
  simp only [Nat.succ_eq_add_one, mul_neg_one, neg_mul]

theorem polygamma_two_re (n : ℕ) (hn : 1 ≤ n) :
    (iteratedDeriv n Complex.digamma 2).re =
      (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * (MO404462Final.zetaInteger (n + 1) - 1) := by
  have h := Complex.reCLM.hasSum (gauss_deriv_at_two n hn)
  have h₀ : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (n + 1)) :=
    (Real.summable_one_div_nat_pow).mpr (by omega)
  have ht : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 2) ^ (n + 1))
      (MO404462Final.zetaInteger (n + 1) - 1) := by
    have he := (hasSum_nat_add_iff' 2).mpr h₀.hasSum
    simpa [MO404462Final.zetaInteger, Finset.sum_range_succ, Nat.cast_add] using he
  have hc := ht.mul_left ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ))
  apply h.unique
  apply hc.congr_fun
  intro k
  change (((-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ) / ((k : ℂ) + 2) ^ (n + 1))).re = _
  have hcast : (((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) /
      ((k : ℝ) + 2) ^ (n + 1) : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ) / ((k : ℂ) + 2) ^ (n + 1) := by push_cast; rfl
  rw [← hcast, Complex.ofReal_re, div_eq_mul_inv, one_div]

theorem jet_archLogDerivative_exact : (jet archLogDerivative).re = MO404462Final.arch := by
  apply jet_archLogDerivative
  · simpa using polygamma_two_re 1 (by decide)
  · convert polygamma_two_re 2 (by decide) using 1
    norm_num [Nat.factorial]
  · convert polygamma_two_re 3 (by decide) using 1
    norm_num [Nat.factorial]
  · convert polygamma_two_re 4 (by decide) using 1
    norm_num [Nat.factorial]

private theorem gamma_regular {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro n h
  have hh := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem logDeriv_neg_exponent {b : ℂ} (hb : b ≠ 0) (s : ℂ) :
    logDeriv (fun z : ℂ => b ^ (-z)) s = -Complex.log b := by
  have hd := ((hasDerivAt_id s).neg.const_cpow (c := b) (Or.inl hb)).deriv
  change deriv (fun z : ℂ => b ^ (-z)) s = _ at hd
  rw [logDeriv_apply, hd]
  simp only [id_eq, Pi.neg_apply]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hb)]

private theorem logDeriv_GammaC {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℂ s = -((Real.log 2 + Real.log Real.pi : ℝ) : ℂ) + Complex.digamma s := by
  let b : ℂ := 2 * Real.pi
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hb' : b = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hd : DifferentiableAt ℂ (fun z : ℂ => b ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (.inl hb)
  have hg := (gamma_regular hs)
  change logDeriv (fun z : ℂ => 2 * b ^ (-z) * Gamma z) s = _
  have hn : 2 * b ^ (-s) ≠ 0 := mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (.inl hb))
  rw [logDeriv_mul (f := fun z : ℂ => 2 * b ^ (-z)) (g := Gamma) s hn
      (Gamma_ne_zero_of_re_pos hs) (hd.const_mul 2) hg,
    logDeriv_const_mul s 2 (by norm_num), logDeriv_neg_exponent hb, hb',
    ← ofReal_log (by positivity), Real.log_mul (by norm_num) Real.pi_ne_zero]
  rfl

variable (K : Type*) [Field K] [NumberField K]

theorem logDeriv_completionMultiplier_eq_arch (hD : |discr K| = (163 : ℤ) ^ 16)
    (hR : nrRealPlaces K = 0) (hC : nrComplexPlaces K = 12)
    {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) :
    logDeriv (completionMultiplier K) s = archLogDerivative s := by
  let b : ℂ := (163 : ℂ) ^ (16 : ℕ)
  have hb : b ≠ 0 := pow_ne_zero _ (by norm_num)
  have hb' : b = (((163 : ℝ) ^ (16 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  have h₀ := ne_zero_of_re_pos hs
  have h₁' := sub_ne_zero.mpr h₁
  have ha : HasDerivAt (fun z : ℂ => b ^ (z / 2))
      (b ^ (s / 2) * log b * (1 / 2)) s := by
    simpa only [id_eq] using ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow (c := b) (.inl hb)
  have hd : DifferentiableAt ℂ Gammaℂ s := by
    have he : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact (((differentiableAt_id.neg).const_cpow (.inl he)).const_mul 2).mul
      (gamma_regular hs)
  have hn : Gammaℂ s ≠ 0 := by
    rw [Gammaℂ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr
      (.inl (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
      (Gamma_ne_zero_of_re_pos hs)
  have hcp : b ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hb)
  have hlog : logDeriv (fun z : ℂ => b ^ (z / 2)) s = log b / 2 := by
    rw [logDeriv_apply, ha.deriv]
    field_simp
  have he : completionMultiplier K = fun z : ℂ => z * (z - 1) * (b ^ (z / 2) * Gammaℂ z ^ 12) := by
    funext z
    simp only [completionMultiplier, gammaFactor, hD, hR, hC, pow_zero, mul_one,
      Int.cast_pow, Int.cast_ofNat, b]
  rw [he]
  have hpn : Gammaℂ s ^ (12 : ℕ) ≠ 0 := pow_ne_zero 12 hn
  have hd₁ : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  have hid : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  rw [logDeriv_mul (f := fun z : ℂ => z * (z - 1))
      (g := fun z : ℂ => b ^ (z / 2) * Gammaℂ z ^ (12 : ℕ)) s
      (mul_ne_zero h₀ h₁') (mul_ne_zero hcp hpn) (hid.mul hd₁)
      (ha.differentiableAt.mul (hd.pow _)),
    logDeriv_mul (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1) s h₀ h₁' hid hd₁,
    logDeriv_mul (f := fun z : ℂ => b ^ (z / 2)) (g := fun z => Gammaℂ z ^ (12 : ℕ))
      s hcp hpn ha.differentiableAt (hd.pow _),
    logDeriv_fun_pow hd, logDeriv_GammaC hs, hlog, hb', ← ofReal_log (by positivity),
    Real.log_pow]
  simp only [archLogDerivative, sub_zero, logDeriv_apply,
    deriv_sub_const, deriv_id'', one_div]
  push_cast
  ring

theorem jet_completionMultiplier_eq_arch (hD : |discr K| = (163 : ℤ) ^ 16)
    (hR : nrRealPlaces K = 0) (hC : nrComplexPlaces K = 12) :
    (jet (logDeriv (completionMultiplier K))).re = MO404462Final.arch := by
  rw [jet_congr (h := archLogDerivative) ?_, jet_archLogDerivative_exact]
  have hnear : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hnear] with s hs
  exact logDeriv_completionMultiplier_eq_arch K hD hR hC (zero_lt_one.trans hs)
    (by rintro rfl; norm_num at hs)

end
end MO404462Q1
