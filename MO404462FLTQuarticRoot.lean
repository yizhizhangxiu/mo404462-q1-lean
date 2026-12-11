import MO404462FLTQuarticData
import Theorems.Thm_LanglandsTunnell_TateLocal_stdRootNumberAt_mul_of_hasConductorExponentAt_zero
import Theorems.Thm_LanglandsTunnell_TateLocal_stdRootNumberAt_one
import Theorems.Thm_LanglandsTunnell_TateLocal_psiLocal_ne_one
import Theorems.Thm_LanglandsTunnell_TateLocal_addCharLevel_psiLocal_eq_count_differentIdeal

/-! Evaluate the genuine local epsilon integrals for the quartic Frobenius
characters and multiply over all finite places of the sextic field. -/

namespace MO404462Q1

noncomputable section

open NumberField NumberField.TateGlobal IsDedekindDomain OMA.S_mo_404462
open LanglandsTunnell.TateLocal LanglandsTunnell.HeckeTate
open scoped NumberField

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase
private abbrev V := HeightOneSpectrum (𝓞 M)

theorem quartic_local_root_native (v : V) :
    stdRootNumberAt M v (quarticLocalTateChar v) =
      quarticArtinPrimeValue v ^ FractionalIdeal.count M v (differentIdeal ℤ (𝓞 M)) := by
  have hunit : ‖(quarticLocalTateChar v (AdelicLevel.uniformizerUnit M v) : ℂ)‖ = 1 := by
    rw [quarticLocalTateChar_uniformizer, quarticArtinPrimeValue_norm]
  have h := stdRootNumberAt_mul_of_hasConductorExponentAt_zero M v 1 (quarticLocalTateChar v) 0
    (hasConductorExponentAt_one_zero M v) (quarticLocalTateChar_unramified v) (by simp) hunit
    (psiLocal_ne_one M v)
  have he : (1 : (v.adicCompletion M)ˣ →* ℂˣ) * quarticLocalTateChar v = quarticLocalTateChar v :=
    MonoidHom.ext fun u => one_mul _
  exact (congrArg (stdRootNumberAt M v) he.symm).trans (by
    simpa only [Nat.cast_zero, zero_add, addCharLevel_psiLocal_eq_count_differentIdeal,
      quarticLocalTateChar_uniformizer, stdRootNumberAt_one, mul_one] using h)

theorem quartic_finite_root_native :
    (∏ᶠ v : V, stdRootNumberAt M v (quarticLocalTateChar v)) = 1 := by
  simpa only [quartic_local_root_native] using quarticDifferent_localPowerProduct

theorem quartic_hecke_root_of_local_restrictions_native
    (χ : (AdeleRing (𝓞 M) M)ˣ →* ℂˣ) (h : ∀ v : V, localChar χ v = quarticLocalTateChar v) :
    heckeRootNumber M χ (fun _ _ => 1) (fun _ _ => 0) = -1 := by
  simp only [quarticHeckeRootNumber_native, h, quartic_finite_root_native]

/-- The global root number in the original Hecke--Tate normalization for
the specific idèle character constructed from the cyclic quartic extension. -/
theorem quartic_hecke_root_native :
    heckeRootNumber M quarticIdeleCharacter (fun _ _ => 1) (fun _ _ => 0) = -1 :=
  quartic_hecke_root_of_local_restrictions_native _ quartic_local_restriction_native

end
end MO404462Q1
