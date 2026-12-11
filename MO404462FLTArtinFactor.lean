import MO404462FLTHadamard
import MO404462QuarticTowerEuler

namespace MO404462Q1

open NumberField IsDedekindDomain OMA.S_mo_404462
open scoped NumberField Classical Topology

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev K24 := AdjoinRoot definingPolynomial
private abbrev M := QuarticBase

private theorem weighted_factors {K : Type} [Field K] [NumberField K]
    (χ : HeightOneSpectrum (𝓞 K) → ℂ) (hχ : ∀ v, ‖χ v‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : Multipliable (fun v : HeightOneSpectrum (𝓞 K) =>
      (1 - χ v * (Ideal.absNorm v.asIdeal : ℂ)^(-s))⁻¹) := by
  let t (v : HeightOneSpectrum (𝓞 K)) := (Ideal.absNorm v.asIdeal : ℂ)^(-s)
  let f (v : HeightOneSpectrum (𝓞 K)) := -(χ v * t v)
  have hle (v) : ‖f v‖ ≤ ‖t v‖ := by
    rw [show ‖f v‖ = ‖χ v‖ * ‖t v‖ by simp [f]]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ v)
  have hsum : Summable fun v => ‖f v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (dedekindZeta_prime_product_native K s hs).2.1
  have hn (v : HeightOneSpectrum (𝓞 K)) : 1 + f v ≠ 0 := by
    have hN : 1 < Ideal.absNorm v.asIdeal := by
      have hpos : 0 < Ideal.absNorm v.asIdeal := Nat.pos_iff_ne_zero.mpr
        ((Ideal.absNorm_ne_zero_iff v.asIdeal).mpr (v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot))
      have hne : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
      omega
    have ht : ‖t v‖ < 1 := by
      dsimp [t]
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hN) (by linarith)
    intro he
    have hfv : f v = -1 := by linear_combination he
    have hlt := (hle v).trans_lt ht
    simp [hfv] at hlt
  simpa only [f, t, sub_eq_add_neg] using
    (multipliable_one_add_of_summable hsum).inv₀ (tprod_one_add_ne_zero_of_summable hn hsum)

/-- On the original Lean toolchain, the degree-24 zeta is the degree-12
zeta times the square of the primitive quartic Euler product. -/
theorem quartic_artin_square_native {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K24 s = dedekindZeta QuadraticFixedField s *
      quarticEuler quarticArtinPrimeValue s ^ 2 := by
  have hK := towerEulerFactor_hasProd_of_prime_product M K24
    (dedekindZeta_prime_product_native K24 s hs).1
  have hT := towerEulerFactor_hasProd_of_prime_product M QuadraticFixedField
    (dedekindZeta_prime_product_native QuadraticFixedField s hs).1
  have hχ := weighted_factors quarticArtinPrimeValue (fun v => (quarticArtinPrimeValue_norm v).le) hs
  have hd := weighted_factors (fun v => (quarticArtinPrimeValue v)⁻¹)
    (fun v => by rw [norm_inv, quarticArtinPrimeValue_norm, inv_one]) hs
  have he : dedekindZeta K24 s = dedekindZeta QuadraticFixedField s *
      (quarticEuler quarticArtinPrimeValue s * quarticEuler (fun v => (quarticArtinPrimeValue v)⁻¹) s) :=
    hK.unique ((hT.mul (hχ.hasProd.mul hd.hasProd)).congr_fun (fun v => quartic_tower_local_identity v s))
  rwa [quarticEuler_inverse_eq _ quarticArtinPrimeValue_inversion, ← pow_two] at he

end
end MO404462Q1
