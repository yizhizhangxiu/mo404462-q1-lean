import MO404462FLTContinuation
import P2M.Sol.S_NumberField_exists_hadamard_logDeriv_expansion_of_completedZeta_package

/-! The counted genus-one logarithmic derivative on Lean 4.33.1.
The same enumeration appears in the convergent series and the central multiplicity. -/

namespace MO404462Q1

noncomputable section

open Filter NumberField OMA.S_mo_404462
open P2MW.S_NumberField_exists_hadamard_logDeriv_expansion_of_completedZeta_package
open FLT.Gapsw80T32D1aBoundaryCaseDecomp
open FLT.Gapsw80T36D1appXiEndpointResidueProof
open FLT.Gapsw80T38D1b1CanonicalProductLogDerivProof
open FLT.Gapsw80T33D1apZetaExtQuotientDecomp
open FLT.Gapsw80T40D1b0bZeroFreeExpLinearProof
open FLT.Gapsw80T34D1apaThreeFourOneIneqDecomp
open FLT.Gapsw80T42D1b0a0XiNonzeroInfZerosProof
open FLT.Gapsw80T43CompletedZetaRealSuperlinearProof
open FLT.Gapsw80T45D1b0a1bCanonicalProductEntireOrderProof
open FLT.Gapsw80T46D1b0a1cEntireQuotientOfOrderMatchProof
open FLT.Gapsw80T47D1b0a1aZeroEnumSummableSubDecomp
open FLT.Gapsw80T48D1b0a1aiZeroEnumWithMultProof
open FLT.Gapsw80T49D1b0a1aiiEnumNormSqSummableProof
open FLT.Gapsw80T50D1b0a2MinModulusSubDecomp
open FLT.Gapsw80T51D1b0a2bNonvanishSubTwoExpLinearProof
open FLT.Gapsw80T52D1b0a2aBoasMinModulusSubDecomp
open FLT.Gapsw80T53D1b0a2aiiAnnulusToGlobalGrowthProof
open FLT.Gapsw80T54D1b0a2aiZeroCountBoasCoreSubDecomp
open FLT.Gapsw80T55D1b0a2aiAZeroCountJensenBoundProof
open FLT.Gapsw80T56D1b0a2aiBBoasCartanMinModulusSubDecomp
open FLT.Gapsw80T57D1b0a2aiBGammaCartanGoodRadiusProof
open FLT.Gapsw80T58D1b0a2aiBAlphaFarTailProductLowerBoundProof
open FLT.Gapsw80T35D1apa0ThreeFourOneIneqProof
open FLT.Gapsw80T59D1b0a2aiBBetaMinModulusAssemblyProof

/-- The prime ideals here are indexed by precisely the height-one spectrum
used in the quartic Frobenius and the splitting certificates. -/
theorem dedekindZeta_prime_product_native (K : Type) [Field K] [NumberField K]
    (s : ℂ) (hs : 1 < s.re) :
    let N := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℂ)
    HasProd (fun v => (1 - N v ^ (-s))⁻¹) (dedekindZeta K s) ∧
      Summable (fun v => ‖N v ^ (-s)‖) ∧
      dedekindZeta K s = Complex.exp (∑' v, -Complex.log (1 - N v ^ (-s))) := by
  obtain ⟨Λ, hd, hr, he, hB, hend, hsl⟩ := NumberField.exists_completedDedekindZeta_package K
  let : S18.HADPkg K := ⟨Λ, hd, hr, he, hB, hend, hsl⟩
  let e : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ≃ {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥} :=
    ⟨fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩, fun I => ⟨I.1, I.2.1, I.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hp := FLT.Gapsw80T30D2d0cLocalEulerFactorProof.gapsw80_t30_sat_D2d0b_unconditional
  obtain ⟨hsum, hexp⟩ := FLT.Gapsw80T28D2d0aSummabilityProof.gapsw80_t28_D2d0_of_D2d0b hp K s hs
  let t (I : {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}) := (Ideal.absNorm I.1 : ℂ) ^ (-s)
  refine ⟨(e.hasProd_iff (f := fun I => (1 - t I)⁻¹)).mpr (hp K s hs),
    (e.summable_iff (f := fun I => ‖t I‖)).mpr hsum, hexp.trans ?_⟩
  exact congrArg Complex.exp (e.tsum_eq (fun I => -Complex.log (1 - t I))).symm

private theorem summable_regularized_poles {ρ : ℕ → ℂ} (hρ : ∀ j, ρ j ≠ 0)
    (hsum : Summable fun j => (Complex.normSq (ρ j))⁻¹)
    (s : ℂ) (hs : ∀ j, s ≠ ρ j) :
    Summable (fun j => (s - ρ j)⁻¹ + (ρ j)⁻¹) := by
  refine (hsum.mul_left (2 * ‖s‖)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [gapsw80_t38_eventually_large_norm hρ hsum
    (show 0 < 2 * (‖s‖ + 1) by positivity)] with j hj
  have hpos := norm_pos_iff.mpr (hρ j)
  have hsub : ‖ρ j‖ / 2 ≤ ‖s - ρ j‖ := by
    have h := norm_sub_norm_le (ρ j) s
    rw [norm_sub_rev] at h
    linarith
  have hn : s - ρ j ≠ 0 := sub_ne_zero.mpr (hs j)
  have hr := hρ j
  rw [show (s - ρ j)⁻¹ + (ρ j)⁻¹ = s * ((s - ρ j) * ρ j)⁻¹ by field_simp; ring,
    norm_mul, norm_inv, norm_mul, Complex.normSq_eq_norm_sq]
  calc ‖s‖ * (‖s - ρ j‖ * ‖ρ j‖)⁻¹
      ≤ ‖s‖ * (‖ρ j‖ / 2 * ‖ρ j‖)⁻¹ := by
        gcongr
    _ = 2 * ‖s‖ * (‖ρ j‖ ^ 2)⁻¹ := by field_simp

/-- The analytic order of each zero equals its number of occurrences in
the same series that represents the logarithmic derivative. -/
theorem exists_counted_hadamard_native (K : Type) [Field K] [NumberField K] :
    ∃ (F : ℂ → ℂ) (B : ℂ) (ρ : ℕ → ℂ), Differentiable ℂ F ∧
      IsDedekindZetaContinuation K (zetaOfCompletion K F) ∧
      (∀ j, F (ρ j) = 0 ∧ 0 < (ρ j).re ∧ (ρ j).re < 1) ∧
      Summable (fun j => (Complex.normSq (ρ j))⁻¹) ∧
      (∀ z, Nat.card {j | ρ j = z} = multiplicity F z) ∧
      (∀ s : ℂ, (∀ j, s ≠ ρ j) →
        HasSum (fun j => (s - ρ j)⁻¹ + (ρ j)⁻¹) (logDeriv F s - B)) ∧
      (∀ s : ℂ, F s ≠ 0 → HasSum
        (fun z : ℂ => (multiplicity F z : ℂ) * ((s - z)⁻¹ + z⁻¹)) (logDeriv F s - B)) := by
  obtain ⟨Λ, hd, hr, he, hB, hend, hsl⟩ := NumberField.exists_completedDedekindZeta_package K
  let : S18.HADPkg K := ⟨Λ, hd, hr, he, hB, hend, hsl⟩
  obtain ⟨F, hF, hEq, hgrowth⟩ := hB
  have hstrip := gapsw80_t32_D1a_of_D1aSub
    (gapsw80_t33_D1ap_of_D1apa
      (gapsw80_t34_D1apa_of_D1apa0 gapsw80_t35_D1apa0_closed)) gapsw80_t36_D1app_closed
  obtain ⟨h0, hinf⟩ := gapsw80_t42_D1b0a0_closed gapsw80_t43_SL_closed K F hF hEq hgrowth
  obtain ⟨ρ, hz, hsum, hcount⟩ := gapsw80_t47_D1b0a1a_of_i_ii
    gapsw80_t48_D1b0a1ai_closed gapsw80_t49_D1b0a1aii_closed F hF h0 hinf hgrowth
  have hρ : ∀ j, ρ j ≠ 0 := fun j h => h0 (h ▸ hz j)
  let P (z : ℂ) := ∏' j, (1 - z / ρ j) * Complex.exp (z / ρ j)
  obtain ⟨hP, ho⟩ := gapsw80_t45_D1b0a1b_closed ρ hρ hsum
  obtain ⟨g, hg, hne, hprod⟩ := gapsw80_t46_D1b0a1c_closed F P hF h0 hP
    (by simp [P]) (fun z => (hcount z).symm.trans (ho z).symm)
  have hgrowth' := gapsw80_t50_D1b0a2_of_D1b0a2ab
    (gapsw80_t52_D1b0a2a_of_D1b0a2ai_ii
      (gapsw80_t54_D1b0a2ai_of_D1b0a2aiA_iB gapsw80_t55_D1b0a2aiA_closed
        (gapsw80_t56_D1b0a2aiB_of_far_near_cartan
          gapsw80_t58_farTailProductLowerBound_proof
          gapsw80_t59_minModulusFromFarAndGoodRadius_proof
          gapsw80_t57_cartanGoodRadiusExists_proof))
      gapsw80_t53_entireGrowthFromAnnulusCircles)
    gapsw80_t51_D1b0a2b_closed F g ρ hF hgrowth hsum hg hne hprod
  obtain ⟨A, B, hexp⟩ := gapsw80_t40_D1b0b_closed g hg hne hgrowth'
  have series (s : ℂ) (hs : ∀ j, s ≠ ρ j) :
      HasSum (fun j => (s - ρ j)⁻¹ + (ρ j)⁻¹) (logDeriv F s - B) := by
    have hprod' : F = fun z => Complex.exp (A + B * z) * P z := by
      funext z
      rw [hprod, hexp]
    have h := gapsw80_t38_D1b1_closed A B ρ hρ hsum s hs
    rw [← hprod'] at h
    rw [h, add_sub_cancel_left]
    exact (summable_regularized_poles hρ hsum s hs).hasSum
  refine ⟨F, B, ρ, hF, isContinuation_zetaOfCompletion K hF ?_,
    fun j => ⟨hz j, hstrip K F hF hEq _ (hz j)⟩, hsum, hcount, series, ?_⟩
  · intro s hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [hEq s (Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)) hs1, he s hs]
    unfold gammaFactor
    ring
  · intro s hs
    apply ((series s fun j heq => hs (heq ▸ hz j)).tsum_fiberwise ρ).congr_fun
    intro z
    have hc (j : ρ ⁻¹' {z}) : ρ j.val = z := j.property
    simp only [hc, tsum_const, nsmul_eq_mul]
    exact congrArg (fun n : ℕ => (n : ℂ) * ((s - z)⁻¹ + z⁻¹)) (hcount z).symm

end
end MO404462Q1
