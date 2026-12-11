import MO404462FLTHadamard
import MO404462NormalSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace MO404462Q1

open Complex Filter Set NumberField IsDedekindDomain
open scoped NumberField Topology

noncomputable section

private def logTerm (q k : ℕ) (s : ℂ) : ℂ :=
  -Complex.exp (-((k+1 : ℕ) * Real.log q : ℝ) * s) / (k+1)

private theorem logTerm_as_power {q : ℕ} (hq : 0 < q) (k : ℕ) (s : ℂ) :
    logTerm q k s = -((q : ℂ)^(-s))^(k+1) / (k+1) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold logTerm
  have hlog : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg q)).symm
  rw [Complex.cpow_def_of_ne_zero hq', ← Complex.exp_nat_mul, hlog]
  push_cast
  congr 3
  ring

private theorem deriv_logTerm (q k : ℕ) : deriv (logTerm q k) = primePowerFunction q k := by
  funext z
  have h := (((hasDerivAt_id z).const_mul (-((k+1 : ℕ) * Real.log q : ℝ) : ℂ)).cexp.neg.div_const
    (k+1 : ℂ))
  have hh : deriv (logTerm q k) z = _ := h.deriv
  rw [hh, primePowerFunction]
  simp only [id_eq, mul_one]
  push_cast
  field_simp

/-- Differentiate the absolutely convergent prime-power logarithm on an
open half-plane containing 2, and apply the five-term jet of the certificate. -/
theorem euler_jet_native (K : Type) [Field K] [NumberField K] {Z : ℂ → ℂ}
    (hZ : OMA.S_mo_404462.IsDedekindZetaContinuation K Z) :
    HasSum (fun a : HeightOneSpectrum (𝓞 K) × ℕ => primePowerTerm (Ideal.absNorm a.1.asIdeal) a.2)
      (jet (-logDeriv Z)).re := by
  let V := HeightOneSpectrum (𝓞 K)
  let N (v : V) := Ideal.absNorm v.asIdeal
  have hN (v : V) : 1 < N v := by
    have hp : 0 < N v := Nat.pos_iff_ne_zero.mpr
      ((Ideal.absNorm_ne_zero_iff v.asIdeal).mpr (v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot))
    have hn : N v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  let σ : ℂ := 3 / 2
  let U : Set ℂ := {z | σ.re < z.re}
  have hσ : 1 < σ.re := by norm_num [σ]
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h₂ : (2 : ℂ) ∈ U := by norm_num [U, σ]
  let A (v : V) := ‖(N v : ℂ)^(-σ)‖
  let f (a : V × ℕ) := logTerm (N a.1) a.2
  let u (a : V × ℕ) := A a.1 * (1/2 : ℝ)^a.2
  let g (z : ℂ) := ∑' a : V × ℕ, f a z
  have hA : Summable A := (dedekindZeta_prime_product_native K σ hσ).2.1
  have hsum : Summable u := hA.mul_of_nonneg
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    (fun _ => norm_nonneg _) (fun _ => by positivity)
  have hmono (v : V) (z : ℂ) (hz : z ∈ U) :
      ‖(N v : ℂ)^(-z)‖ ≤ A v ∧ A v ≤ 1/2 := by
    have hp := Nat.zero_lt_of_lt (hN v)
    have hone : (1 : ℝ) ≤ N v := by exact_mod_cast (hN v).le
    dsimp [A]
    rw [Complex.norm_natCast_cpow_of_pos hp, Complex.norm_natCast_cpow_of_pos hp,
      Complex.neg_re, Complex.neg_re]
    constructor
    · exact Real.rpow_le_rpow_of_exponent_le hone (neg_le_neg (le_of_lt hz))
    · calc
        (N v : ℝ)^(-σ.re) ≤ (N v : ℝ)^(-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hone (neg_le_neg hσ.le)
        _ ≤ 1/2 := by
          rw [Real.rpow_neg_one, one_div]
          exact (inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr
            (by exact_mod_cast (hN v) : (2 : ℝ) ≤ N v)
  have hb (a : V × ℕ) (z : ℂ) (hz : z ∈ U) : ‖f a z‖ ≤ u a := by
    obtain ⟨v,k⟩ := a
    obtain ⟨hm,hh⟩ := hmono v z hz
    change ‖logTerm (N v) k z‖ ≤ A v * (1/2 : ℝ)^k
    rw [logTerm_as_power (Nat.zero_lt_of_lt (hN v)), norm_div, norm_neg, norm_pow]
    have hk : (1 : ℝ) ≤ ‖(k : ℂ)+1‖ := by
      rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
      exact_mod_cast (Nat.succ_pos k)
    calc
      _ ≤ ‖(N v : ℂ)^(-z)‖^(k+1) := div_le_self (by positivity) hk
      _ ≤ A v * (1/2 : ℝ)^k := by rw [pow_succ']; gcongr; exact hm.trans hh
  have hdiff (a : V × ℕ) : Differentiable ℂ (f a) := by unfold f logTerm; fun_prop
  have hg : DifferentiableOn ℂ g U := Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun a => (hdiff a).differentiableOn) hU hb
  have hu := (tendstoUniformlyOn_tsum (s := U) hsum hb).tendstoLocallyUniformlyOn
  have hexp (z : ℂ) (hz : z ∈ U) : Z z = Complex.exp (-g z) := by
    have hs := hσ.trans (show σ.re < z.re from hz)
    rw [(hZ.2 z hs).unique (hasSum_dedekindZeta_ideals K hs),
      (dedekindZeta_prime_product_native K z hs).2.2]
    apply congrArg Complex.exp
    have hsz : Summable (fun a => f a z) := hsum.of_norm_bounded (fun a => hb a z hz)
    change _ = -(∑' a : V × ℕ, f a z)
    have hslice (v : V) : Summable (fun k => f (v,k) z) :=
      hsz.comp_injective (i := fun k : ℕ => (v,k)) (fun _ _ he => congrArg Prod.snd he)
    rw [hsz.tsum_prod' hslice, ← tsum_neg]
    apply tsum_congr
    intro v
    have hlt := ((hmono v z hz).1.trans (hmono v z hz).2).trans_lt (by norm_num : (1/2 : ℝ) < 1)
    have hh := (Complex.hasSum_taylorSeries_neg_log' hlt).neg
    have hterm (k : ℕ) : f (v,k) z = -(((N v : ℂ)^(-z))^(k+1) / (k+1)) := by
      rw [show f (v,k) z = logTerm (N v) k z from rfl,
        logTerm_as_power (Nat.zero_lt_of_lt (hN v)), neg_div]
    rw [tsum_congr hterm, hh.tsum_eq, neg_neg]
  have hder : deriv g =ᶠ[𝓝 (2 : ℂ)] -logDeriv Z := by
    filter_upwards [hU.mem_nhds h₂] with z hz
    have he : Z =ᶠ[𝓝 z] (fun s => Complex.exp (-g s)) := by
      filter_upwards [hU.mem_nhds hz] with s hs
      exact hexp s hs
    have hd := ((hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt.neg.cexp).deriv
    change deriv (fun s => Complex.exp (-g s)) z = _ at hd
    rw [Pi.neg_apply, (logDeriv_congr_nhds he).eq_of_nhds, logDeriv_apply, hd]
    field_simp
    rfl
  apply hasSum_primePowerJet N (fun v => Nat.zero_lt_of_lt (hN v))
  intro k _
  have ht := hasSum_iteratedDeriv_of_locallyUniform hU (fun a z _ => (hdiff a).analyticAt z) hu h₂ (k+1)
  rw [iteratedDeriv_succ', (hder.iteratedDeriv k).eq_of_nhds] at ht
  simpa only [f, iteratedDeriv_succ', deriv_logTerm, Complex.reCLM_apply] using Complex.reCLM.hasSum ht

end
end MO404462Q1
