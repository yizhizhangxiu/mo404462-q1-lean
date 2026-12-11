import MO404462Final
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! The fifth-order certificate in terms of complex zeros and prime-ideal norms. -/

open Filter
open scoped Topology

namespace MO404462Q1

open MO404462Final

noncomputable section

/-- The normalized differential operator applied to a logarithmic derivative at 2. -/
def jet (g : ℂ → ℂ) : ℂ :=
  g 2 - (14949 / 10000) * iteratedDeriv 1 g 2 +
    (4821 / 5000) * iteratedDeriv 2 g 2 -
    (407 / 1500) * iteratedDeriv 3 g 2 +
    (6393 / 120000) * iteratedDeriv 4 g 2

theorem jet_congr {g h : ℂ → ℂ} (he : g =ᶠ[𝓝 (2 : ℂ)] h) :
    jet g = jet h := by
  simp only [jet, he.eq_of_nhds, he.iteratedDeriv_eq]

theorem jet_add {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g 2) (hh : AnalyticAt ℂ h 2) :
    jet (g + h) = jet g + jet h := by
  simp only [jet, Pi.add_apply, iteratedDeriv_add hg.contDiffAt hh.contDiffAt]
  ring

theorem jet_neg (g : ℂ → ℂ) : jet (-g) = -jet g := by
  simp only [jet, Pi.neg_apply, iteratedDeriv_neg]
  ring

theorem jet_re (g : ℂ → ℂ) :
    (jet g).re = (g 2).re - (14949 / 10000) * (iteratedDeriv 1 g 2).re +
      (4821 / 5000) * (iteratedDeriv 2 g 2).re -
      (407 / 1500) * (iteratedDeriv 3 g 2).re +
      (6393 / 120000) * (iteratedDeriv 4 g 2).re := by
  simp only [jet, Complex.add_re, Complex.sub_re, Complex.mul_re]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- A zero's contribution before taking real parts. -/
def zeroTerm (ρ : ℂ) : ℂ :=
  (2 - ρ)⁻¹ + (14949 / 10000) * ((2 - ρ)⁻¹)^2 +
    (4821 / 2500) * ((2 - ρ)⁻¹)^3 +
    (407 / 250) * ((2 - ρ)⁻¹)^4 +
    (6393 / 5000) * ((2 - ρ)⁻¹)^5

theorem iteratedDeriv_inv_sub_two (n : ℕ) (ρ : ℂ) :
    iteratedDeriv n (fun s => (s - ρ)⁻¹) 2 =
      (-1 : ℂ)^n * n.factorial * (2 - ρ) ^ (-1 - (n : ℤ)) := by
  rw [iteratedDeriv_eq_iterate]
  simpa only [one_mul, one_pow, mul_one] using
    congrFun (iter_deriv_inv_linear_sub n (1 : ℂ) ρ) 2

theorem jet_inv_sub (ρ : ℂ) : jet (fun s => (s - ρ)⁻¹) = zeroTerm ρ := by
  simp only [jet, zeroTerm, iteratedDeriv_inv_sub_two]
  norm_num [zpow_neg, inv_pow]
  ring

/-- Assemble the real fifth-order expression from five unconditional sums.
The zeroth derivative may use a separate convergence argument. -/
theorem hasSum_jet_re {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ n : ℕ, n ≤ 4 →
      HasSum (fun i => (iteratedDeriv n (f i) 2).re) (iteratedDeriv n g 2).re) :
    HasSum (fun i => (jet (f i)).re) (jet g).re := by
  simp only [jet_re]
  have h0 := h 0 (by decide)
  simp only [iteratedDeriv_zero] at h0
  exact (((h0.sub ((h 1 (by decide)).mul_left (14949 / 10000))).add
    ((h 2 (by decide)).mul_left (4821 / 5000))).sub
    ((h 3 (by decide)).mul_left (407 / 1500))).add
    ((h 4 (by decide)).mul_left (6393 / 120000))

theorem zeroTerm_re (ρ : ℂ) :
    (zeroTerm ρ).re = fifthKernel (2 - ρ.re) (ρ.im ^ 2) := by
  let a := 2 - ρ.re
  let b := ρ.im
  let D : ℝ := a^2 + b^2
  have hD : Complex.normSq (2 - ρ) = D := by
    simp [D, a, b, Complex.normSq_apply, pow_two]
  have hi : (2 - ρ)⁻¹ = ⟨a / D, b / D⟩ := by
    apply Complex.ext
    · simp [Complex.inv_re, hD, a, div_eq_mul_inv]
    · simp [Complex.inv_im, hD, b, div_eq_mul_inv]
  unfold zeroTerm
  rw [hi]
  change _ = numerator5 a (b ^ 2) / D^5
  conv_lhs =>
    simp only [Complex.add_re, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  change _ = (a * D ^ 4 + (14949 / 10000) * (a ^ 2 - b ^ 2) * D ^ 3 +
    (4821 / 2500) * (a ^ 3 - 3 * a * b ^ 2) * D ^ 2 +
    (407 / 250) * (a ^ 4 - 6 * a ^ 2 * b ^ 2 + (b ^ 2) ^ 2) * D +
    (6393 / 5000) * (a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * (b ^ 2) ^ 2)) / D ^ 5
  by_cases hz : D = 0
  · simp [hz]
  · field_simp [hz]
    ring

theorem zeroTerm_re_center : (zeroTerm center).re = weight := by
  rw [zeroTerm_re]
  convert fifthKernel_center using 2 <;> norm_num [center]

theorem zeroTerm_re_add_reflect_nonneg {ρ : ℂ} (hl : 0 ≤ ρ.re) (hu : ρ.re ≤ 1) :
    0 ≤ (zeroTerm ρ).re + (zeroTerm (1 - ρ)).re := by
  rw [zeroTerm_re, zeroTerm_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub, neg_sq]
  have hx : ((1 / 2 : ℝ) - ρ.re)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
  have h₁ : 2 - ρ.re = 3 / 2 + (1 / 2 - ρ.re) := by ring
  have h₂ : 2 - (1 - ρ.re) = 3 / 2 - (1 / 2 - ρ.re) := by ring
  rw [h₁, h₂]
  exact fifthKernel_pair_nonneg _ _ hx (sq_nonneg _)

/-- Real Hadamard sums can be indexed by the entire divisor. The reflected half
sum removes the need to choose representatives of the two-element orbits. -/
theorem center_le_zeroSum (mult : ℂ → ℕ)
    (href : ∀ ρ, mult (1 - ρ) = mult ρ)
    (hstrip : ∀ ρ, mult ρ ≠ 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hsum : Summable (fun ρ : ℂ => (mult ρ : ℝ) * (zeroTerm ρ).re)) :
    (mult center : ℝ) * weight ≤ ∑' ρ : ℂ, (mult ρ : ℝ) * (zeroTerm ρ).re := by
  classical
  let f : ℂ → ℝ := fun ρ => if ρ = center then 0 else (mult ρ : ℝ) * (zeroTerm ρ).re
  let e : ℂ ≃ ℂ :=
    { toFun := fun ρ => 1 - ρ
      invFun := fun ρ => 1 - ρ
      left_inv := fun ρ => by ring
      right_inv := fun ρ => by ring }
  have hs : Summable f := hsum.congr_cofinite (by
    filter_upwards [Filter.eventually_cofinite_ne center] with ρ hρ
    change _ = (if ρ = center then 0 else _)
    simp only [hρ, ↓reduceIte])
  have hse : Summable (fun ρ => f (e ρ)) := e.summable_iff.mpr hs
  have hsym : ∑' ρ, f (e ρ) = ∑' ρ, f ρ := e.tsum_eq f
  have hc (ρ : ℂ) : 1 - ρ = center ↔ ρ = center := by
    constructor
    · intro h
      linear_combination -h
    · intro h
      rw [h]
      norm_num [center]
  have hp : ∀ ρ, 0 ≤ f ρ + f (e ρ) := by
    intro ρ
    change 0 ≤ f ρ + f (1 - ρ)
    by_cases hρ : ρ = center
    · change 0 ≤ (if ρ = center then 0 else _) + (if 1 - ρ = center then 0 else _)
      subst ρ
      have hcenter : 1 - center = center := (hc center).mpr rfl
      simp only [hcenter, eq_self, ↓reduceIte, add_zero, le_refl]
    · change 0 ≤ (if ρ = center then 0 else _) + (if 1 - ρ = center then 0 else _)
      simp only [hρ, mt (hc ρ).mp hρ, ↓reduceIte, href, ← mul_add]
      by_cases hm : mult ρ = 0
      · simp [hm]
      · exact mul_nonneg (Nat.cast_nonneg _) (zeroTerm_re_add_reflect_nonneg
          (hstrip ρ hm).1 (hstrip ρ hm).2)
  have hnonneg : 0 ≤ ∑' ρ : ℂ, (f ρ + f (e ρ)) := tsum_nonneg hp
  rw [hs.tsum_add hse, hsym] at hnonneg
  rw [hsum.tsum_eq_add_tsum_ite center, zeroTerm_re_center]
  change _ ≤ _ + ∑' ρ, f ρ
  linarith

/-- The contribution of the (k+1)-st power of a prime ideal of norm (q). -/
def primePowerTerm (q : ℕ) (k : ℕ) : ℝ :=
  Real.log q * eulerPoly ((k + 1 : ℕ) * Real.log q) / (q : ℝ) ^ (2 * (k + 1))

/-- A local logarithmic Euler summand in the exponential form. -/
def primePowerFunction (q k : ℕ) (s : ℂ) : ℂ :=
  (Real.log q : ℂ) * Complex.exp (-((k + 1 : ℕ) * Real.log q : ℝ) * s)

theorem jet_primePowerFunction (q k : ℕ) (hq : 0 < q) :
    (jet (primePowerFunction q k)).re = primePowerTerm q k := by
  let x : ℝ := (k + 1 : ℕ) * Real.log q
  let f : ℂ → ℂ := fun s => Complex.exp ((-(x : ℂ)) * s)
  have ha : AnalyticAt ℂ f 2 := by unfold f; fun_prop
  change (jet (fun s => (Real.log q : ℂ) * f s)).re = _
  have hscalar (n : ℕ) :
      iteratedDeriv n (fun s => (Real.log q : ℂ) * f s) 2 =
        (Real.log q : ℂ) * ((-(x : ℂ)) ^ n * Complex.exp ((-(x : ℂ)) * 2)) := by
    rw [iteratedDeriv_const_mul _ ha.contDiffAt]
    simp only [f, iteratedDeriv_cexp_const_mul]
  simp only [jet, hscalar, f]
  have hpow (n : ℕ) : Real.exp ((n : ℝ) * Real.log q) = (q : ℝ) ^ n := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, Real.exp_log hq', pow_succ]
  have hexp : Real.exp (-x * 2) = ((q : ℝ) ^ (2 * (k + 1)))⁻¹ := by
    rw [show -x * 2 = -((2 * (k + 1) : ℕ) : ℝ) * Real.log q by push_cast; unfold x; push_cast; ring,
      neg_mul, Real.exp_neg, hpow]
  have hcomplex : Complex.exp (-(x : ℂ) * 2) = (Real.exp (-x * 2) : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] using
      (Complex.ofReal_exp (-x * 2)).symm
  rw [hcomplex]
  change ((Real.log q : ℂ) * (Real.exp (-x * 2) : ℂ) - _ + _ - _ + _).re = _
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  simp only [← neg_mul, hexp]
  unfold primePowerTerm eulerPoly
  change _ = Real.log q * (1 + _ * x + _ * x^2 + _ * x^3 + _ * x^4) / _
  ring

theorem hasSum_primePowerJet {ι : Type*} (N : ι → ℕ) (hN : ∀ P, 0 < N P)
    (g : ℂ → ℂ)
    (h : ∀ j : ℕ, j ≤ 4 →
      HasSum (fun a : ι × ℕ => (iteratedDeriv j (primePowerFunction (N a.1) a.2) 2).re)
        (iteratedDeriv j g 2).re) :
    HasSum (fun a : ι × ℕ => primePowerTerm (N a.1) a.2) (jet g).re :=
  (hasSum_jet_re h).congr_fun fun a => (jet_primePowerFunction _ _ (hN a.1)).symm

theorem primePowerTerm_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    0 ≤ primePowerTerm q k := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  unfold primePowerTerm eulerPoly
  positivity

theorem eight_mul_sum_primePowerTerm (p : ℕ) (hp : 0 < p) :
    (8 : ℝ) * (∑ k ∈ Finset.range 3, primePowerTerm (p ^ 3) k) =
      primePart p (Real.log p) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, primePowerTerm,
    Nat.cast_pow, Real.log_pow, primePart]
  norm_num
  field_simp [hpR]
  ring

/-- Two disjoint families of eight prime ideals, with norms 2³ and 3³, give
the two actual finite truncations used by the numerical certificate. -/
theorem primeParts_le_eulerSum {ι : Type*} (N : ι → ℕ) (hN : ∀ P, 1 ≤ N P)
    (P₂ P₃ : Fin 8 ↪ ι) (h₂ : ∀ i, N (P₂ i) = 2 ^ 3)
    (h₃ : ∀ i, N (P₃ i) = 3 ^ 3)
    (hsum : Summable (fun a : ι × ℕ => primePowerTerm (N a.1) a.2)) :
    primePart 2 (Real.log 2) + primePart 3 (Real.log 3) ≤
      ∑' a : ι × ℕ, primePowerTerm (N a.1) a.2 := by
  classical
  let S₂ := (Finset.univ.map P₂).product (Finset.range 3)
  let S₃ := (Finset.univ.map P₃).product (Finset.range 3)
  have hd : Disjoint S₂ S₃ := Finset.disjoint_left.mpr (by
    intro a ha hb
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (Finset.mem_product.mp ha).1
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (Finset.mem_product.mp hb).1
    have h := (h₂ i).symm.trans ((congrArg N (hi.trans hj.symm)).trans (h₃ j))
    norm_num at h)
  have hfin (p : ℕ) (hp : 0 < p) (P : Fin 8 ↪ ι) (hP : ∀ i, N (P i) = p ^ 3) :
      ∑ a ∈ (Finset.univ.map P).product (Finset.range 3), primePowerTerm (N a.1) a.2 =
        primePart p (Real.log p) := by
    trans ∑ i ∈ Finset.univ.map P, ∑ k ∈ Finset.range 3, primePowerTerm (N i) k
    · exact Finset.sum_product' _ _ (fun i k => primePowerTerm (N i) k)
    rw [Finset.sum_map]
    simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact eight_mul_sum_primePowerTerm p hp
  have h₂' : (∑ a ∈ S₂, primePowerTerm (N a.1) a.2) = primePart 2 (Real.log 2) := by
    simpa only [Nat.cast_ofNat] using hfin 2 (by decide) P₂ h₂
  have h₃' : (∑ a ∈ S₃, primePowerTerm (N a.1) a.2) = primePart 3 (Real.log 3) := by
    simpa only [Nat.cast_ofNat] using hfin 3 (by decide) P₃ h₃
  rw [← h₂', ← h₃', ← Finset.sum_union hd]
  exact hsum.sum_le_tsum _ fun a _ => primePowerTerm_nonneg (hN a.1) _

end
end MO404462Q1
