import MO404462QuarticIdele
import Definitions.Def_ArtinL_Abelian

/-! Identify the upstream abelian Artin conductor, Frobenius and principal
ideal symbol for the quartic extension. -/

namespace MO404462Q1

open NumberField IsDedekindDomain OMA.S_mo_404462
open Deep.NTSupply LanglandsTunnell.P2.Artin ArtinL.Abelian
open scoped NumberField Classical IsMulCommutative

noncomputable section

local instance : Fact (Irreducible definingPolynomial) := ⟨definingPolynomial_irreducible⟩
private abbrev M := QuarticBase
private abbrev K := AdjoinRoot definingPolynomial
private abbrev G := K ≃ₐ[M] K
private abbrev V := HeightOneSpectrum (𝓞 M)
private abbrev χ := quarticGaloisCharacter

theorem quarticArtin_unramified (v : V) : IsUnramifiedAt χ v := by
  let q := LanglandsTunnell.P2.Artin.primeAbove M K v
  have : Algebra.IsUnramifiedAt (𝓞 M) q := quarticBase_isUnramifiedAt q
  have h : q.inertia G = ⊥ := by
    apply (Subgroup.eq_bot_iff_card _).mpr
    rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal q,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal q G]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  intro σ hσ
  change σ ∈ q.inertia G at hσ
  rw [h, Subgroup.mem_bot] at hσ
  rw [hσ, map_one]

theorem quarticArtin_conductor : conductor χ = ⊤ := by
  have hs (v : V) : swanConductor χ v = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    have h (σ : G) (hσ : σ ∈ ramificationGroup M K v (i+1)) : χ σ = 1 := by
      apply quarticArtin_unramified v
      intro x
      exact Ideal.pow_le_self (Nat.succ_ne_zero _) (hσ x)
    change (_ : ℚ) * (if ∀ σ ∈ ramificationGroup M K v (i+1), χ σ = 1 then 0 else 1) = 0
    split
    · exact mul_zero _
    · rename_i hn
      exact (hn h).elim
  rw [← Ideal.one_eq_top, ArtinL.Abelian.conductor]
  apply finprod_eq_one_of_forall_eq_one
  intro v
  simp [conductorExponent, quarticArtin_unramified, hs]

theorem quarticArtin_not_plus (v : InfinitePlace M) : ¬ IsPlusAt χ v := by
  intro hp
  obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := K) v
  obtain ⟨σ, hc, hs⟩ := quarticCharacter_conjugation w.embedding
  have hmem : σ ∈ MulAction.stabilizer G w := by
    rw [← w.mk_embedding, InfinitePlace.mem_stabilizer_mk_iff]
    exact Or.inr hc
  have ht := hp w hw σ hmem
  rw [ht, Units.val_one] at hs
  norm_num at hs

theorem quarticArtin_frob (v : V) : artinFrob M K v = quarticFrobenius v := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨LanglandsTunnell.P2.Artin.primeAbove M K v,
    inferInstance, primeAbove_ne_bot M K v⟩
  rw [quarticFrobenius_eq_of_liesOver v q (primeAbove_liesOver M K v)]
  rfl

theorem quarticArtin_localValue (v : V) : localValue χ v = quarticArtinPrimeValue v := by
  simp [localValue, quarticArtin_unramified, quarticArtin_frob, quarticArtinPrimeValue]

theorem quarticArtin_idealValue (I : Ideal (𝓞 M)) :
    idealValue χ I = (quarticIdealArtinValue I : ℂ) := by
  unfold idealValue quarticIdealArtinValue
  change _ = (Units.coeHom ℂ) _
  rw [(Units.coeHom ℂ).map_finprod_of_injective Units.val_injective]
  apply finprod_congr
  intro v
  let : v.asIdeal.IsPrime := v.isPrime
  have hc : (Associates.mk v.asIdeal).count (Associates.mk I).factors =
      (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal := by
    obtain rfl | hi := eq_or_ne I 0
    · rw [Associates.mk_zero, Associates.factors_zero, UniqueFactorizationMonoid.normalizedFactors_zero,
        Multiset.count_zero]
      unfold Associates.count
      split <;> rfl
    · exact Ideal.count_associates_factors_eq hi v.isPrime v.ne_bot
  rw [hc, quarticArtin_localValue, map_pow]
  rfl

theorem quarticArtin_nPlus : nPlus χ = 0 := by
  let : IsEmpty {v : InfinitePlace M // v.IsReal ∧ IsPlusAt χ v} :=
    ⟨fun v => quarticArtin_not_plus v.1 v.2.2⟩
  exact Nat.card_of_isEmpty

theorem quarticArtin_completedLSeries (s : ℂ) :
    completedLSeries χ s = ((163 : ℂ)^4) ^ (s / 2) *
      Complex.Gammaℝ (s + 1)^6 * ArtinL.Abelian.LSeries χ s := by
  have hd : |(discr M : ℝ)| = (163 : ℝ)^4 := by
    exact_mod_cast (show |discr M| = (163 : ℤ)^4 by
      rw [← Int.natCast_natAbs]; exact_mod_cast quarticBase_discr_natAbs)
  rw [completedLSeries, quarticArtin_conductor, Ideal.absNorm_top, hd, nMinus,
    quarticArtin_nPlus, quarticBase_realPlaces,
    nrComplexPlaces_eq_zero_iff.mpr quarticBase_isTotallyReal]
  norm_num

theorem quarticArtin_principalSymbol (a : 𝓞 M) (ha : a ≠ 0)
    (hc : principalUnit M a ha ∈ coprimeToModulus M ⊤) :
    χ (artinSymbol M K ⊤ ⟨principalUnit M a ha, hc⟩) =
      quarticIdealArtinValue (Ideal.span {a}) := by
  change χ (raySymbol M (artinFrob M K) (principalUnit M a ha).val) = _
  rw [principalUnit_val, raySymbol, χ.map_finprod_of_injective quarticGaloisCharacter_injective]
  have hn : Ideal.span {a} ≠ 0 := by simpa using ha
  rw [quarticIdealArtinValue_of_ne_zero hn]
  apply finprod_congr
  intro v
  let : v.asIdeal.IsPrime := v.isPrime
  rw [map_zpow, quarticFractionalCount v hn, zpow_natCast, quarticArtin_frob]

/-- Specialize the principal-ideal sign formula to the conductor-one
quartic character. Its input has the form supplied by the upstream
`apply_artinSymbol_eq_prod_sign_of_sub_one_mem_conductor_u0` theorem. -/
theorem quarticIdeleClassCharacter_of_artinSymbol_sign
    (recip : ∀ (a : 𝓞 M) (ha : a ≠ 0) (hc : principalUnit M a ha ∈ coprimeToModulus M ⊤),
      a - 1 ∈ ArtinL.Abelian.conductor χ →
      (χ (artinSymbol M K ⊤ ⟨principalUnit M a ha, hc⟩) : ℂ) =
        ∏ w ∈ (Finset.univ.filter fun w : {w : InfinitePlace M // w.IsReal} => ¬ IsPlusAt χ w.1),
          ((SignType.sign (InfinitePlace.embedding_of_isReal w.2 (a : M)) : ℤ) : ℂ)) :
    ∃ η : IdeleClassGroup (𝓞 M) M →* ℂˣ, Continuous η ∧
      η.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 M) M)) =
        quarticIdeleCharacter := by
  apply exists_quarticIdeleClassCharacter_of_principal
  intro a ha
  have hm : a - 1 ∈ ArtinL.Abelian.conductor χ := by rw [quarticArtin_conductor]; trivial
  have hc := principalUnit_mem_coprimeToModulus M (𝔣 := ⊤) ha (by trivial)
  have hs := recip a ha hc hm
  rw [quarticArtin_principalSymbol] at hs
  simp only [quarticArtin_not_plus, not_false_eq_true, Finset.filter_true] at hs
  let e : {w : InfinitePlace M // w.IsReal} ≃ InfinitePlace M :=
    ⟨Subtype.val, fun w => ⟨w, quarticBase_isTotallyReal.isReal w⟩, fun _ => rfl, fun _ => rfl⟩
  let z := Units.mk0 (a : M) (by exact_mod_cast ha)
  apply Units.ext
  calc
    _ = _ := hs
    _ = ∏ w : InfinitePlace M, ((SignType.sign
        (InfinitePlace.embedding_of_isReal (quarticBase_isTotallyReal.isReal w) (a : M)) : ℤ) : ℂ) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [show (∏ w : InfinitePlace M, ((SignType.sign (InfinitePlace.embedding_of_isReal
        (quarticBase_isTotallyReal.isReal w) (a : M)) : ℤ) : ℂ)) = _ from quarticBase_prod_signs z]
      change (if 0 < Algebra.norm ℚ (a : M) then (1 : ℂ) else -1) = _
      split <;> simp

end
end MO404462Q1

