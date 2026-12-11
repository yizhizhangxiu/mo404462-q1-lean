import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A standalone certificate and final analytic-order argument for MO404462 Q1.
The concrete zeta continuation, Artin factorization and paired analytic identity
are supplied by the caller, not introduced as axioms. -/
namespace MO404462Final
open Real
open scoped BigOperators Topology
noncomputable section

def secondKernel (a t : ℝ) : ℝ :=
  a / (a^2 + t^2) + (a^2 - t^2) / (a^2 + t^2)^2

theorem secondKernel_pair_nonneg (x t : ℝ) (hx : x^2 ≤ 1/4) :
    0 ≤ secondKernel (1+x) t + secondKernel (1-x) t := by
  have hxp : 0 < 1+x := by nlinarith
  have hxm : 0 < 1-x := by nlinarith
  have hA : 0 < (1+x)^2+t^2 := by positivity
  have hB : 0 < (1-x)^2+t^2 := by positivity
  have hpoly : 0 ≤ 4*(t^2)^2 + (8-24*x^2)*t^2 + 4*(1-x^2)^2 := by
    have h : 0 ≤ 8-24*x^2 := by linarith
    positivity
  have heq : secondKernel (1+x) t + secondKernel (1-x) t =
      (4*(t^2)^2 + (8-24*x^2)*t^2 + 4*(1-x^2)^2) /
        (((1+x)^2+t^2)^2 * ((1-x)^2+t^2)^2) := by
    unfold secondKernel
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  rw [heq]
  exact div_nonneg hpoly (by positivity)

def weight : ℝ := (2/3) + (14949/10000)*(2/3)^2 + (4821/2500)*(2/3)^3 +
  (407/250)*(2/3)^4 + (6393/5000)*(2/3)^5

def eulerPoly (x : ℝ) : ℝ :=
  1 + (14949/10000)*x + (4821/5000)*x^2 + (407/1500)*x^3 + (6393/120000)*x^4

def primePart (p : ℕ) (x : ℝ) : ℝ :=
  8 * (3*x) * (eulerPoly (3*x)/(p:ℝ)^6 + eulerPoly (6*x)/(p:ℝ)^12 +
    eulerPoly (9*x)/(p:ℝ)^18)

private theorem primePart_mono (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    primePart p x ≤ primePart p y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold primePart eulerPoly
  gcongr

private theorem log163_upper : log 163 < 5.09376 := by
  have h := Real.log_div_le_sum_range_add (x := (35/291 : ℝ))
    (by norm_num) (by norm_num) 4
  have hr : (1 + (35/291 : ℝ)) / (1 - 35/291) = 163/128 := by norm_num
  rw [hr, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
    norm_num
  rw [h128] at h
  linarith [Real.log_two_lt_d9]

private theorem logPi_lower : 1.14472 < log π := by
  have h := Real.sum_range_le_log_div (x := (141592/6141592 : ℝ))
    (by norm_num) (by norm_num) 2
  have hr : (1 + (141592/6141592 : ℝ))/(1-141592/6141592) = 3.141592/3 := by norm_num
  rw [hr, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  have hp : Real.log 3.141592 < Real.log π :=
    Real.strictMonoOn_log (by norm_num) (by simpa using Real.pi_pos) Real.pi_gt_d6
  linarith [Real.log_three_gt_d9]

set_option maxHeartbeats 3000000 in
private theorem gamma_lower : 0.573 < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 128
  unfold Real.eulerMascheroniSeq at h
  have hH : (5.4331 : ℝ) < (harmonic 128 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have h129 : Real.log (128 + 1 : ℝ) ≤ 7 * Real.log 2 + 1/128 := by
    rw [show (128 + 1 : ℝ) = (2^7)*(129/128) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have hl := Real.log_le_sub_one_of_pos (x := (129/128 : ℝ)) (by norm_num)
    linarith
  have h128' : (((128 : ℕ) : ℝ) + 1) = (128 + 1 : ℝ) := by norm_num
  rw [h128'] at h
  norm_num at h h129
  linarith only [h, hH, h129, Real.log_two_lt_d9]

def zetaInteger (r : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^r

private theorem zetaInteger_ge_partial (r N : ℕ) (hr : 1 < r) :
    (∑ n ∈ Finset.range N, 1/(n:ℝ)^r) ≤ zetaInteger r := by
  exact Summable.sum_le_tsum _ (fun i _ => by positivity)
    (summable_one_div_nat_pow.mpr hr)

private theorem zetaThree_lower : (1.2012:ℝ) ≤ zetaInteger 3 := by
  refine le_trans ?_ (zetaInteger_ge_partial 3 25 (by decide))
  norm_num [Finset.sum_range_succ]

private theorem zetaFive_lower : (1.0368:ℝ) ≤ zetaInteger 5 := by
  refine le_trans ?_ (zetaInteger_ge_partial 5 9 (by decide))
  norm_num [Finset.sum_range_succ]

def arch : ℝ :=
  (3/2 + 8*log 163 + 12*(1-eulerMascheroniConstant-log 2-log π)) +
  (14949/10000)*(5/4-12*(π^2/6-1)) +
  (4821/2500)*(9/8-12*(zetaInteger 3-1)) +
  (407/250)*(17/16-12*(π^4/90-1)) +
  (6393/5000)*(33/32-12*(zetaInteger 5-1))

theorem numeric_lt_four :
    arch - primePart 2 (log 2) - primePart 3 (log 3) < 4*weight := by
  have hpi2 : (3.141592:ℝ)^2 ≤ π^2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
  have hpi4 : (3.141592:ℝ)^4 ≤ π^4 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 4
  have hl2 : (0.693147:ℝ) < log 2 := (by norm_num : (0.693147:ℝ) < 0.6931471803).trans log_two_gt_d9
  have hl3 : (1.098612:ℝ) < log 3 := (by norm_num : (1.098612:ℝ) < 1.0986122885).trans log_three_gt_d9
  have he2 : (3.29:ℝ) ≤ primePart 2 (log 2) :=
    le_trans (by norm_num [primePart, eulerPoly]) (primePart_mono 2 (x := 0.693147) (by norm_num) hl2.le)
  have he3 : (1.18:ℝ) ≤ primePart 3 (log 3) :=
    le_trans (by norm_num [primePart, eulerPoly]) (primePart_mono 3 (x := 1.098612) (by norm_num) hl3.le)
  unfold arch weight
  linarith only [log163_upper, logPi_lower, gamma_lower, hl2, hpi2, hpi4,
    zetaThree_lower, zetaFive_lower, he2, he3]

theorem order_lt_four (m : ℕ) (h : (m:ℝ)*weight ≤
    arch - primePart 2 (log 2) - primePart 3 (log 3)) : m < 4 := by
  have hw : 0 < weight := by norm_num [weight]
  have hr : (m:ℝ) < 4 := lt_of_mul_lt_mul_right (h.trans_lt numeric_lt_four) hw.le
  exact_mod_cast hr

abbrev center : ℂ := 1/2

theorem twice_order_le_of_factorization {Z L R : ℂ → ℂ} {m n : ℕ}
    (hL : AnalyticAt ℂ L center) (hR : AnalyticAt ℂ R center)
    (hZ : Z =ᶠ[𝓝 center] (L^2)*R)
    (hm : analyticOrderAt Z center = (m : ℕ∞))
    (hn : analyticOrderAt L center = (n : ℕ∞)) : 2*n ≤ m := by
  rw [analyticOrderAt_congr hZ, analyticOrderAt_mul (hL.pow 2) hR,
    analyticOrderAt_pow hL, hn, two_nsmul] at hm
  have h : (n : ℕ∞) + (n : ℕ∞) ≤ (m : ℕ∞) := by
    rw [← hm]
    exact le_add_of_nonneg_right bot_le
  have hh : n+n ≤ m := by exact_mod_cast h
  omega

/-- Conditional endpoint: hbound is the Hadamard/Euler bridge for the actual
zeta continuation, and hmEven and hnPos come from its and Artin's functional equations. -/
theorem final_of_bridge {Z L R : ℂ → ℂ} {m n : ℕ}
    (hL : AnalyticAt ℂ L center) (hR : AnalyticAt ℂ R center)
    (hZ : Z =ᶠ[𝓝 center] (L^2)*R)
    (hm : analyticOrderAt Z center = (m : ℕ∞))
    (hn : analyticOrderAt L center = (n : ℕ∞))
    (hmEven : Even m) (hnPos : 0 < n)
    (hbound : (m:ℝ)*weight ≤ arch - primePart 2 (log 2) - primePart 3 (log 3)) :
    analyticOrderAt Z center = 2 ∧ deriv L center ≠ 0 := by
  have hlt := order_lt_four m hbound
  have hle := twice_order_le_of_factorization hL hR hZ hm hn
  obtain ⟨k, hk⟩ := hmEven
  have hmeq : m = 2 := by omega
  have hneq : n = 1 := by omega
  have h1 : analyticOrderAt L center = 1 := by simpa [hneq] using hn
  have hd := analyticOrderAt_deriv_of_pos hL (n := 0) (by simpa using h1)
  rw [Nat.cast_zero] at hd
  exact ⟨by simpa [hmeq] using hm, hL.deriv.analyticOrderAt_eq_zero.mp hd⟩

/-- The derivative-shaped conclusion appearing in the upstream Q1 statement. -/
theorem double_zero_derivatives {Z : ℂ → ℂ} (hZ : AnalyticAt ℂ Z center)
    (horder : analyticOrderAt Z center = 2) :
    Z center = 0 ∧ deriv Z center = 0 ∧ iteratedDeriv 2 Z center ≠ 0 := by
  have h : analyticOrderAt Z center = ((2 : ℕ) : ℕ∞) := by exact horder
  obtain ⟨hlo, hhi⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hZ).mp h
  exact ⟨by simpa using hlo 0 (by decide), by simpa using hlo 1 (by decide), hhi⟩

/-- The archived, weaker route still proves Artin simplicity: equality of
the Dedekind and twice-Artin orders is not required. -/
theorem artin_simple_of_second_order {m n : ℕ} {B S : ℝ}
    (hB : B < 15.03) (hS : 3.25 < S)
    (hC : (m:ℝ) ≤ (B-S)/2) (hmn : 2*n ≤ m) (hn : Odd n) : n = 1 := by
  have hr : (m:ℝ) < 6 := by linarith
  have hm : m < 6 := by exact_mod_cast hr
  obtain ⟨k,hk⟩ := hn
  omega

#print axioms numeric_lt_four
#print axioms final_of_bridge

end
end MO404462Final

namespace MO404462Final
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Numerator of the paired order-five kernel after clearing positive
denominators, with X the square of the horizontal displacement. The
polynomial and its positive Bernstein decompositions are checked by ring. -/
def p5 (X Y : ℝ) : ℝ :=
    (20854457502381/1310720000:ℝ)*X^0*Y^0 +
    (11714079386187/327680000:ℝ)*X^0*Y^1 +
    (134323307073/4096000:ℝ)*X^0*Y^2 +
    (80949034071/5120000:ℝ)*X^0*Y^3 +
    (11150990307/2560000:ℝ)*X^0*Y^4 +
    (464265837/640000:ℝ)*X^0*Y^5 +
    (6124977/80000:ℝ)*X^0*Y^6 +
    (11511/4000:ℝ)*X^0*Y^7 +
    (-8779/20000:ℝ)*X^0*Y^8 +
    (51/5000:ℝ)*X^0*Y^9 +
    (-11714079386187/327680000:ℝ)*X^1*Y^0 +
    (-388717736481/2048000:ℝ)*X^1*Y^1 +
    (-212142566997/1024000:ℝ)*X^1*Y^2 +
    (-53828274519/640000:ℝ)*X^1*Y^3 +
    (-1575745893/128000:ℝ)*X^1*Y^4 +
    (-21611691/40000:ℝ)*X^1*Y^5 +
    (-492237/4000:ℝ)*X^1*Y^6 +
    (459/500:ℝ)*X^1*Y^7 +
    (357/5000:ℝ)*X^1*Y^8 +
    (134323307073/4096000:ℝ)*X^2*Y^0 +
    (212142566997/1024000:ℝ)*X^2*Y^1 +
    (56440011789/256000:ℝ)*X^2*Y^2 +
    (3686302953/64000:ℝ)*X^2*Y^3 +
    (-31701213/16000:ℝ)*X^2*Y^4 +
    (-1545777/4000:ℝ)*X^2*Y^5 +
    (14287/1000:ℝ)*X^2*Y^6 +
    (51/250:ℝ)*X^2*Y^7 +
    (-80949034071/5120000:ℝ)*X^3*Y^0 +
    (-53828274519/640000:ℝ)*X^3*Y^1 +
    (-3686302953/64000:ℝ)*X^3*Y^2 +
    (-54578853/20000:ℝ)*X^3*Y^3 +
    (-1042029/4000:ℝ)*X^3*Y^4 +
    (104657/2500:ℝ)*X^3*Y^5 +
    (357/1250:ℝ)*X^3*Y^6 +
    (11150990307/2560000:ℝ)*X^4*Y^0 +
    (1575745893/128000:ℝ)*X^4*Y^1 +
    (-31701213/16000:ℝ)*X^4*Y^2 +
    (1042029/4000:ℝ)*X^4*Y^3 +
    (115731/2000:ℝ)*X^4*Y^4 +
    (357/2500:ℝ)*X^4*Y^5 +
    (-464265837/640000:ℝ)*X^5*Y^0 +
    (-21611691/40000:ℝ)*X^5*Y^1 +
    (1545777/4000:ℝ)*X^5*Y^2 +
    (104657/2500:ℝ)*X^5*Y^3 +
    (-357/2500:ℝ)*X^5*Y^4 +
    (6124977/80000:ℝ)*X^6*Y^0 +
    (492237/4000:ℝ)*X^6*Y^1 +
    (14287/1000:ℝ)*X^6*Y^2 +
    (-357/1250:ℝ)*X^6*Y^3 +
    (-11511/4000:ℝ)*X^7*Y^0 +
    (459/500:ℝ)*X^7*Y^1 +
    (-51/250:ℝ)*X^7*Y^2 +
    (-8779/20000:ℝ)*X^8*Y^0 +
    (-357/5000:ℝ)*X^8*Y^1 +
    (-51/5000:ℝ)*X^9*Y^0

private def lower (y : ℝ) : ℝ :=
    (5495284/625:ℝ)*(y)^0 +
    (-2598/125:ℝ)*(y)^1 +
    (-3063439/500:ℝ)*(y)^2 +
    (-4144969/2500:ℝ)*(y)^3 +
    (2301099/2000:ℝ)*(y)^4 +
    (2834221/5000:ℝ)*(y)^5 +
    (116737/2500:ℝ)*(y)^6 +
    (11511/4000:ℝ)*(y)^7 +
    (-8779/20000:ℝ)*(y)^8 +
    (51/5000:ℝ)*(y)^9

private def compact (z : ℝ) : ℝ :=
    (5495284/625:ℝ)*(z)^0*(1-(z))^9 +
    (-2598/125:ℝ)*(z)^1*(1-(z))^8 +
    (-3063439/500:ℝ)*(z)^2*(1-(z))^7 +
    (-4144969/2500:ℝ)*(z)^3*(1-(z))^6 +
    (2301099/2000:ℝ)*(z)^4*(1-(z))^5 +
    (2834221/5000:ℝ)*(z)^5*(1-(z))^4 +
    (116737/2500:ℝ)*(z)^6*(1-(z))^3 +
    (11511/4000:ℝ)*(z)^7*(1-(z))^2 +
    (-8779/20000:ℝ)*(z)^8*(1-(z))^1 +
    (51/5000:ℝ)*(z)^9*(1-(z))^0

private theorem compact_0 (z : ℝ) (ha : (0:ℝ) ≤ z) (hb : z ≤ (1/4:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (0:ℝ)) / (1/4:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (5495284/625:ℝ)*(u)^0*(1-(u))^9 +
    (74179839/1250:ℝ)*(u)^1*(1-(u))^8 +
    (7105323829/40000:ℝ)*(u)^2*(1-(u))^7 +
    (3094644779/10000:ℝ)*(u)^3*(1-(u))^6 +
    (885176910291/2560000:ℝ)*(u)^4*(1-(u))^5 +
    (2630936205899/10240000:ℝ)*(u)^5*(1-(u))^4 +
    (2599886474063/20480000:ℝ)*(u)^6*(1-(u))^3 +
    (13177700890551/327680000:ℝ)*(u)^7*(1-(u))^2 +
    (9713353359101/1310720000:ℝ)*(u)^8*(1-(u))^1 +
    (793220721231/1310720000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_1 (z : ℝ) (ha : (1/4:ℝ) ≤ z) (hb : z ≤ (1/2:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (1/4:ℝ)) / (1/4:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (793220721231/1310720000:ℝ)*(u)^0*(1-(u))^9 +
    (4564619623057/1310720000:ℝ)*(u)^1*(1-(u))^8 +
    (2880233418463/327680000:ℝ)*(u)^2*(1-(u))^7 +
    (2088407997343/163840000:ℝ)*(u)^3*(1-(u))^6 +
    (956574414017/81920000:ℝ)*(u)^4*(1-(u))^5 +
    (715538149/102400:ℝ)*(u)^5*(1-(u))^4 +
    (55748568469/20480000:ℝ)*(u)^6*(1-(u))^3 +
    (6788456849/10240000:ℝ)*(u)^7*(1-(u))^2 +
    (116713279/1280000:ℝ)*(u)^8*(1-(u))^1 +
    (27533423/5120000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_2 (z : ℝ) (ha : (1/2:ℝ) ≤ z) (hb : z ≤ (11/20:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (1/2:ℝ)) / (1/20:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (27533423/5120000:ℝ)*(u)^0*(1-(u))^9 +
    (509975863/12800000:ℝ)*(u)^1*(1-(u))^8 +
    (33337190129/256000000:ℝ)*(u)^2*(1-(u))^7 +
    (630395750783/2560000000:ℝ)*(u)^3*(1-(u))^6 +
    (949119031223/3200000000:ℝ)*(u)^4*(1-(u))^5 +
    (60344061412111/256000000000:ℝ)*(u)^5*(1-(u))^4 +
    (316038173817199/2560000000000:ℝ)*(u)^6*(1-(u))^3 +
    (210066800545849/5120000000000:ℝ)*(u)^7*(1-(u))^2 +
    (4014157283058529/512000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (1677860199000039/2560000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_3 (z : ℝ) (ha : (11/20:ℝ) ≤ z) (hb : z ≤ (23/40:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (11/20:ℝ)) / (1/40:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (1677860199000039/2560000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (3153929869713551/640000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (20870153847739207/1280000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (159302996648139353/5120000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (771639134033088647/20480000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (613772094425983613/20480000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (79992807533114767/5120000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (420667700794409827/81920000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (631285393434117491/655360000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (25705821085216073/327680000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_4 (z : ℝ) (ha : (23/40:ℝ) ≤ z) (hb : z ≤ (47/80:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (23/40:ℝ)) / (1/80:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (25705821085216073/327680000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (756828945167550451/1310720000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (608983028394559267/327680000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (4487694916591165039/1310720000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (10397636796381886639/2621440000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (31311868035886844077/10485760000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (7637158934315357303/5242880000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (9307688966542750291/20971520000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (6483241847099682097/83886080000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (2029121765446424619/335544320000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_5 (z : ℝ) (ha : (47/80:ℝ) ≤ z) (hb : z ≤ (3/5:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (47/80:ℝ)) / (1/80:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (2029121765446424619/335544320000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (5295612194818457377/167772160000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (818408733580921737/10485760000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (107854757009244067/655360000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (14516085908813807/40960000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (1504150445258073/2560000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (100101284480423/160000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (3998541132913/10000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (87652043433/625000000000:ℝ)*(u)^8*(1-(u))^1 +
    (406625609/19531250000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_6 (z : ℝ) (ha : (3/5:ℝ) ≤ z) (hb : z ≤ (5/8:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (3/5:ℝ)) / (1/40:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (406625609/19531250000:ℝ)*(u)^0*(1-(u))^9 +
    (17602043931/62500000000:ℝ)*(u)^1*(1-(u))^8 +
    (161317042009/100000000000:ℝ)*(u)^2*(1-(u))^7 +
    (818894365781/160000000000:ℝ)*(u)^3*(1-(u))^6 +
    (2556139618233/256000000000:ℝ)*(u)^4*(1-(u))^5 +
    (1025870591617/81920000000:ℝ)*(u)^5*(1-(u))^4 +
    (6662123028523/655360000000:ℝ)*(u)^6*(1-(u))^3 +
    (5429510805099/1048576000000:ℝ)*(u)^7*(1-(u))^2 +
    (2529938566609/1677721600000:ℝ)*(u)^8*(1-(u))^1 +
    (4024897443/20971520000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_7 (z : ℝ) (ha : (5/8:ℝ) ≤ z) (hb : z ≤ (7/10:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (5/8:ℝ)) / (3/40:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (4024897443/20971520000:ℝ)*(u)^0*(1-(u))^9 +
    (4001888936013/1677721600000:ℝ)*(u)^1*(1-(u))^8 +
    (12986329607751/1048576000000:ℝ)*(u)^2*(1-(u))^7 +
    (46471305974493/1310720000000:ℝ)*(u)^3*(1-(u))^6 +
    (20419242654111/327680000000:ℝ)*(u)^4*(1-(u))^5 +
    (72054756955149/1024000000000:ℝ)*(u)^5*(1-(u))^4 +
    (131614904853669/2560000000000:ℝ)*(u)^6*(1-(u))^3 +
    (75403321439979/3200000000000:ℝ)*(u)^7*(1-(u))^2 +
    (24690830382489/4000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (7063978131951/10000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_8 (z : ℝ) (ha : (7/10:ℝ) ≤ z) (hb : z ≤ (17/20:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (7/10:ℝ)) / (3/20:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (7063978131951/10000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (8409157206279/1250000000000:ℝ)*(u)^1*(1-(u))^8 +
    (536741573706363/20000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (2364248890584237/40000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (3191207276314689/40000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (11021851489177713/160000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (12237983567000157/320000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (8456834820966663/640000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (6618830993331549/2560000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (559929720688803/2560000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_9 (z : ℝ) (ha : (17/20:ℝ) ≤ z) (hb : z ≤ (19/20:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (17/20:ℝ)) / (1/10:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (559929720688803/2560000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (3986391814777679/2560000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (3048322952468483/640000000000000:ℝ)*(u)^2*(1-(u))^7 +
    (5236066926125779/640000000000000:ℝ)*(u)^3*(1-(u))^6 +
    (11067343372288349/1280000000000000:ℝ)*(u)^4*(1-(u))^5 +
    (7398568916076473/1280000000000000:ℝ)*(u)^5*(1-(u))^4 +
    (1544011001946407/640000000000000:ℝ)*(u)^6*(1-(u))^3 +
    (380740881794831/640000000000000:ℝ)*(u)^7*(1-(u))^2 +
    (197549045012987/2560000000000000:ℝ)*(u)^8*(1-(u))^1 +
    (10727722486711/2560000000000000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity


private theorem compact_10 (z : ℝ) (ha : (19/20:ℝ) ≤ z) (hb : z ≤ (1:ℝ)) :
    0 ≤ compact z := by
  let u : ℝ := (z - (19/20:ℝ)) / (1/20:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have h : compact z = (
    (10727722486711/2560000000000000:ℝ)*(u)^0*(1-(u))^9 +
    (9209946212821/512000000000000:ℝ)*(u)^1*(1-(u))^8 +
    (128784266281/5120000000000:ℝ)*(u)^2*(1-(u))^7 +
    (22144082473/1280000000000:ℝ)*(u)^3*(1-(u))^6 +
    (3533487451/64000000000:ℝ)*(u)^4*(1-(u))^5 +
    (531847451/3200000000:ℝ)*(u)^5*(1-(u))^4 +
    (37386403/160000000:ℝ)*(u)^6*(1-(u))^3 +
    (1374331/8000000:ℝ)*(u)^7*(1-(u))^2 +
    (5221/80000:ℝ)*(u)^8*(1-(u))^1 +
    (51/5000:ℝ)*(u)^9*(1-(u))^0) := by
    dsimp [compact, u]
    ring
  rw [h]
  positivity

private theorem compact_nonneg (z : ℝ) (ha : 0 ≤ z) (hb : z ≤ 1) :
    0 ≤ compact z := by
  by_cases h0 : z ≤ (1/4:ℝ)
  · exact compact_0 z (by linarith) h0
  by_cases h1 : z ≤ (1/2:ℝ)
  · exact compact_1 z (by linarith) h1
  by_cases h2 : z ≤ (11/20:ℝ)
  · exact compact_2 z (by linarith) h2
  by_cases h3 : z ≤ (23/40:ℝ)
  · exact compact_3 z (by linarith) h3
  by_cases h4 : z ≤ (47/80:ℝ)
  · exact compact_4 z (by linarith) h4
  by_cases h5 : z ≤ (3/5:ℝ)
  · exact compact_5 z (by linarith) h5
  by_cases h6 : z ≤ (5/8:ℝ)
  · exact compact_6 z (by linarith) h6
  by_cases h7 : z ≤ (7/10:ℝ)
  · exact compact_7 z (by linarith) h7
  by_cases h8 : z ≤ (17/20:ℝ)
  · exact compact_8 z (by linarith) h8
  by_cases h9 : z ≤ (19/20:ℝ)
  · exact compact_9 z (by linarith) h9
  exact compact_10 z (by linarith) (by linarith)

private theorem lower_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ lower y := by
  have h1 : 0 < 1+y := by linarith
  have h1n : 1+y ≠ 0 := ne_of_gt h1
  have hz0 : 0 ≤ y/(1+y) := div_nonneg hy h1.le
  have hz1 : y/(1+y) ≤ 1 := (div_le_iff₀ h1).2 (by linarith)
  have hs : 1 - y/(1+y) = 1/(1+y) := by field_simp; ring
  have h : compact (y/(1+y)) = lower y / (1+y)^9 := by
    unfold compact lower
    rw [hs]
    simp only [div_pow, one_pow, div_mul_div_comm, mul_one]
    field_simp [h1n]
  have hc := compact_nonneg _ hz0 hz1
  rw [h] at hc
  have hd : 0 < (1+y)^9 := by positivity
  exact (div_le_div_iff_of_pos_right hd).mp (by simpa using hc)

theorem p5_nonneg (X Y : ℝ) (hX : 0 ≤ X) (hX' : X ≤ 1/4) (hY : 0 ≤ Y) :
    0 ≤ p5 X Y := by
  have hx : 0 ≤ 4*X := by positivity
  have hx' : 0 ≤ 1-4*X := by linarith
  have hp : p5 X Y = lower Y + (
    Y^0*((9330011671213/1310720000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (7225602565473/131072000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (15303390700977/81920000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (7409503506603/20480000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (2242532574531/5120000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (217224544833/640000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (6576606969/40000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (56898657/1250:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (6892991/1250:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^1*((11720889887307/327680000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (89939299526523/327680000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (18862825725567/20480000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (564902557479/320000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (86579534313/40960:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (259053458013/160000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (123960540357/160000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (4234937931/20000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (63267981/2500:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^2*((159418999361/4096000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (305657106813/1024000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (4098383452809/4096000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (3921298924989/2048000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (2342475224073/1024000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (111824424027/64000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (53321495833/64000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (3627851991/16000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (21570399/800:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^3*((89437930583/5120000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (697284826209/5120000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (2376944623449/5120000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (4627205083851/5120000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (1406542408767/1280000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (136721105201/160000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (66400283429/160000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (2301650637/20000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (279010081/20000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^4*((8205583587/2560000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (32985761409/1280000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (116027080641/1280000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (29152193193/160000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (585975484107/2560000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (47114363343/256000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (5919053151/64000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (424930059/16000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (13346409/4000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^5*((101485549/640000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (826923177/640000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (1473223941/320000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (2998245481/320000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (1524811869/128000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (6201164949/640000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (393890189/80000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (14291253/10000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (3628281/20000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^6*((2389393/80000:ℝ)*(4*X)^0*(1-(4*X))^9 +
    (2380419/10000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (66400103/80000:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (66148117/40000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (32947887/16000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (32821537/20000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (65390017/80000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (9305229/40000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (579311/20000:ℝ)*(4*X)^8*(1-(4*X))^1) +
    Y^7*((459/2000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (1479/800:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (26061/4000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (52479/4000:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (13209/800:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (53193/4000:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (1071/160:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (7701/4000:ℝ)*(4*X)^8*(1-(4*X))^1 +
    (969/4000:ℝ)*(4*X)^9*(1-(4*X))^0) +
    Y^8*((357/20000:ℝ)*(4*X)^1*(1-(4*X))^8 +
    (357/2500:ℝ)*(4*X)^2*(1-(4*X))^7 +
    (2499/5000:ℝ)*(4*X)^3*(1-(4*X))^6 +
    (2499/2500:ℝ)*(4*X)^4*(1-(4*X))^5 +
    (2499/2000:ℝ)*(4*X)^5*(1-(4*X))^4 +
    (2499/2500:ℝ)*(4*X)^6*(1-(4*X))^3 +
    (2499/5000:ℝ)*(4*X)^7*(1-(4*X))^2 +
    (357/2500:ℝ)*(4*X)^8*(1-(4*X))^1 +
    (357/20000:ℝ)*(4*X)^9*(1-(4*X))^0) +
    Y^9*(0)) := by
    unfold p5 lower
    ring
  rw [hp]
  have h := lower_nonneg Y hY
  positivity

def numerator5 (a Y : ℝ) : ℝ :=
    let D := a^2 + Y
    a*D^4 + (14949/10000)*(a^2-Y)*D^3 +
    (4821/2500)*(a^3-3*a*Y)*D^2 +
    (407/250)*(a^4-6*a^2*Y+Y^2)*D +
    (6393/5000)*(a^5-10*a^3*Y+5*a*Y^2)

def fifthKernel (a Y : ℝ) : ℝ := numerator5 a Y / (a^2+Y)^5

theorem fifthKernel_pair_nonneg (x Y : ℝ) (hx : x^2 ≤ 1/4) (hY : 0 ≤ Y) :
    0 ≤ fifthKernel (3/2+x) Y + fifthKernel (3/2-x) Y := by
  let a : ℝ := 3/2+x
  let b : ℝ := 3/2-x
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hb : 0 < b := by dsimp [b]; nlinarith
  have hA : 0 < a^2+Y := by positivity
  have hB : 0 < b^2+Y := by positivity
  have hN : numerator5 a Y*(b^2+Y)^5 + (a^2+Y)^5*numerator5 b Y =
      p5 (x^2) Y := by
    dsimp [a,b,numerator5,p5]
    ring
  change 0 ≤ numerator5 a Y/(a^2+Y)^5 + numerator5 b Y/(b^2+Y)^5
  rw [div_add_div _ _ (pow_ne_zero _ (ne_of_gt hA)) (pow_ne_zero _ (ne_of_gt hB)), hN]
  exact div_nonneg (p5_nonneg _ _ (sq_nonneg x) hx hY) (by positivity)

#print axioms fifthKernel_pair_nonneg
end
end MO404462Final

namespace MO404462Final
open Real
open scoped Topology
noncomputable section

theorem fifthKernel_center : fifthKernel (3/2) 0 = weight := by
  norm_num [fifthKernel, numerator5, weight]

/-- An explicit interface for the analytic proof. The hypothesis is the
Hadamard/Euler identity, already grouped by reflection, with a nonnegative
Euler tail. The nonnegativity of the zero sum is proved here, not assumed. -/
theorem bound_of_paired_identity {ι : Type*} {m : ℕ} (x y : ι → ℝ)
    (hx : ∀ i, (x i)^2 ≤ 1/4) (hy : ∀ i, 0 ≤ y i)
    (tail : ℝ) (htail : 0 ≤ tail)
    (hidentity : (m:ℝ)*weight + (∑' i : ι, (fifthKernel (3/2+x i) (y i) +
      fifthKernel (3/2-x i) (y i))) =
      arch - primePart 2 (log 2) - primePart 3 (log 3) - tail) :
    (m:ℝ)*weight ≤ arch - primePart 2 (log 2) - primePart 3 (log 3) := by
  have hs : 0 ≤ (∑' i : ι, (fifthKernel (3/2+x i) (y i) +
      fifthKernel (3/2-x i) (y i))) :=
    tsum_nonneg fun i => fifthKernel_pair_nonneg (x i) (y i) (hx i) (hy i)
  linarith only [hs, htail, hidentity]

#print axioms bound_of_paired_identity
end
end MO404462Final

namespace MO404462Final
open scoped Topology

theorem order_even_of_reflection {F : ℂ → ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F center)
    (hm : analyticOrderAt F center = (m : ℕ∞))
    (hFE : F =ᶠ[𝓝 center] (fun s => F (1-s))) : Even m := by
  obtain he | ho := Nat.even_or_odd m
  · exact he
  · exfalso
    have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp hm).2
    have hd := Filter.EventuallyEq.iteratedDeriv_eq m hFE
    rw [iteratedDeriv_comp_const_sub] at hd
    have hc : 1-center = center := by norm_num [center]
    simp only [hc, ho.neg_one_pow, smul_eq_mul, neg_one_mul] at hd
    exact hnz (CharZero.eq_neg_self_iff.mp hd)

theorem order_odd_of_negative_reflection {F : ℂ → ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F center)
    (hm : analyticOrderAt F center = (m : ℕ∞))
    (hFE : F =ᶠ[𝓝 center] (fun s => -F (1-s))) : Odd m := by
  obtain he | ho := Nat.even_or_odd m
  · exfalso
    have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp hm).2
    have hd := Filter.EventuallyEq.iteratedDeriv_eq m hFE
    have hc : 1-center = center := by norm_num [center]
    rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_const_sub] at hd
    simp only [hc, he.neg_one_pow, one_smul] at hd
    exact hnz (CharZero.eq_neg_self_iff.mp hd)
  · exact ho

/-- Removing a locally nonvanishing completion factor does not change the order. -/
theorem order_completion_eq {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F center) (hG : AnalyticAt ℂ G center) (hG₀ : G center ≠ 0) :
    analyticOrderAt (G*F) center = analyticOrderAt F center := by
  rw [analyticOrderAt_mul hG hF, hG.analyticOrderAt_eq_zero.mpr hG₀, zero_add]

end MO404462Final
