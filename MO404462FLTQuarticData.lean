import MO404462QuarticReal
import MO404462QuarticIdele
import MO404462QuarticProduct
import Definitions.Def_LanglandsTunnell_HeckeTate

/-! The native Hecke--Tate Euler, gamma and root factors over the actual sextic
field. The parameters below are the odd real type of our quartic character. -/

namespace MO404462Q1

noncomputable section

open NumberField NumberField.InfinitePlace IsDedekindDomain Polynomial OMA.S_mo_404462
open NumberField.TateGlobal AutomorphicForm LanglandsTunnell LanglandsTunnell.HeckeTate
open LanglandsTunnell.TateLocal LanglandsTunnell.Converse
open scoped NumberField Classical NNReal

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase
private abbrev V := HeightOneSpectrum (𝓞 M)
private abbrev Char := (AdeleRing (𝓞 M) M)ˣ →* ℂˣ

/-- The unramified local character with the arithmetic Frobenius value. -/
def quarticLocalTateChar (v : V) : (v.adicCompletion M)ˣ →* ℂˣ where
  toFun u := quarticGaloisCharacter (quarticFrobenius v) ^
    (-WithZero.log (Valued.v (u : v.adicCompletion M)))
  map_one' := by simp
  map_mul' u w := by
    rw [Units.val_mul, map_mul, WithZero.log_mul ((_root_.map_ne_zero _).mpr u.ne_zero)
      ((_root_.map_ne_zero _).mpr w.ne_zero), neg_add, zpow_add]

theorem quarticLocalTateChar_unramified (v : V) :
    HasConductorExponentAt M v (quarticLocalTateChar v) 0 := by
  apply (hasConductorExponentAt_zero_iff M v).mpr
  intro u hu
  simp [quarticLocalTateChar, hu]

theorem quarticLocalTateChar_uniformizer (v : V) :
    (quarticLocalTateChar v (AdelicLevel.uniformizerUnit M v) : ℂ) = quarticArtinPrimeValue v := by
  simp [quarticLocalTateChar, AdelicLevel.valued_uniformizerUnit, quarticArtinPrimeValue]

theorem quarticLocalTateChar_different_product :
    (∏ᶠ v : V, (quarticLocalTateChar v (AdelicLevel.uniformizerUnit M v) : ℂ) ^
      FractionalIdeal.count M v (differentIdeal ℤ (𝓞 M))) = 1 := by
  simpa only [quarticLocalTateChar_uniformizer] using quarticDifferent_localPowerProduct

theorem quartic_local_restriction_native (v : V) :
    localChar quarticIdeleCharacter v = quarticLocalTateChar v := by
  apply MonoidHom.ext
  intro u
  exact quarticIdeleCharacter_finite v u

theorem quartic_arch_restriction_native (w : InfinitePlace M) :
    IsArchCompAt M quarticIdeleCharacter w 0 1 := fun x => quartic_real_tate_parameter w x

theorem quartic_unramified_at_native (v : V) : IsUnramifiedCharAt quarticIdeleCharacter v :=
  fun u h hi => quartic_tate_unramified v u h hi

def quarticHeckeDatumNative (χ : Char) : LDatum V :=
  heckeDatum M χ (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)

theorem quarticHeckeDatum_local_native (χ : Char) (v : V) (hu : IsUnramifiedCharAt χ v) :
    (quarticHeckeDatumNative χ).euler v =
      C 1 - C (localChar χ v (AdelicLevel.uniformizerUnit M v) : ℂ) * X ∧
    (quarticHeckeDatumNative χ).dual v =
      C 1 - C ((localChar χ v (AdelicLevel.uniformizerUnit M v) : ℂ)⁻¹) * X := by
  classical
  simp [quarticHeckeDatumNative, heckeDatum, hu, localChar_apply, uniformizerIdele]

private theorem real_count : Fintype.card {w : InfinitePlace M // w.IsReal} = 6 := by
  let : IsTotallyReal M := quarticBase_isTotallyReal
  change nrRealPlaces M = 6
  rw [← IsTotallyReal.finrank, quarticBase_degree]

theorem quarticHeckeDatum_LFun_native (s : ℂ) :
    (quarticHeckeDatumNative quarticIdeleCharacter).LFun s = quarticEuler quarticArtinPrimeValue s ∧
    (quarticHeckeDatumNative quarticIdeleCharacter).LFunDual s = quarticEuler quarticArtinPrimeValue s := by
  have hp (v : V) := quarticHeckeDatum_local_native quarticIdeleCharacter v (quartic_unramified_at_native v)
  constructor
  · unfold LDatum.LFun quarticEuler
    apply tprod_congr
    intro v
    rw [(hp v).1, quartic_local_restriction_native, quarticLocalTateChar_uniformizer]
    simp [quarticHeckeDatumNative, heckeDatum]
  · rw [← quarticEuler_inverse_eq quarticArtinPrimeValue quarticArtinPrimeValue_inversion]
    unfold LDatum.LFunDual quarticEuler
    apply tprod_congr
    intro v
    rw [(hp v).2, quartic_local_restriction_native, quarticLocalTateChar_uniformizer]
    simp [quarticHeckeDatumNative, heckeDatum]

private theorem complex_count : Fintype.card {w : InfinitePlace M // w.IsComplex} = 0 :=
  nrComplexPlaces_eq_zero_iff.mpr quarticBase_isTotallyReal

theorem quarticHeckeDatum_arch_native (χ : Char) (s : ℂ) :
    (quarticHeckeDatumNative χ).archFactor s = Complex.Gammaℝ (s + 1)^6 ∧
    (quarticHeckeDatumNative χ).archFactorDual s = Complex.Gammaℝ (s + 1)^6 := by
  classical
  simp [quarticHeckeDatumNative, heckeDatum, LDatum.archFactor, LDatum.archFactorDual,
    signShift, real_count, complex_count, Multiset.nsmul_singleton]
  ring

theorem quarticHeckeRootNumber_native (χ : Char) :
    heckeRootNumber M χ (fun _ _ => 1) (fun _ _ => 0) =
      - (∏ᶠ v : V, stdRootNumberAt M v (localChar χ v)) := by
  classical
  simp [heckeRootNumber, real_count, show Complex.I ^ 6 = -1 by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]; norm_num]

theorem quartic_idele_nontrivial_normOne_native (χ : Char) (w : InfinitePlace M)
    (harch : IsArchCompAt M χ w 0 1) :
    ∃ x ∈ normOneIdeles M, χ x ≠ 1 := by
  let x := archUnitHom w (-1)
  have hx : x ^ 2 = 1 := by
    change (archUnitHom w (-1)) ^ 2 = 1
    rw [← map_pow, neg_one_sq, map_one]
  let δ : (AdeleRing (𝓞 M) M)ˣ →* ℝ≥0 := MeasureTheory.distribHaarChar (AdeleRing (𝓞 M) M)
  have hd : δ x ^ 2 = 1 := by rw [← map_pow, hx, map_one]
  refine ⟨x, (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hd, ?_⟩
  intro he
  have ha := harch (-1)
  change (χ x : ℂ) = _ at ha
  rw [he] at ha
  norm_num at ha

end
end MO404462Q1
