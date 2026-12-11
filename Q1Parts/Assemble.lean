import OMAStatements.S_mo_404462
import Q1Parts.Continuation
import Q1Parts.OrderBound
import Q1Parts.Factorization

/-! Assemble the six subproblems directly against the original Q1 statement. -/

namespace Q1Parts

open MO404462Q1 OMA.S_mo_404462

local instance : Fact (Irreducible definingPolynomial) := ⟨irreducible⟩

theorem orderTwo {Z : ℂ → ℂ}
    (hZ : IsDedekindZetaContinuation (AdjoinRoot definingPolynomial) Z) :
    analyticOrderAt Z (1 / 2) = 2 := by
  obtain ⟨T, hT⟩ := continuation QuadraticFixedField
  obtain ⟨L, _, hL, _, hfactor⟩ := squareFactor hZ hT
  have hcenter : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hz : Z (1 / 2) = 0 := calc
    Z (1 / 2) = L (1 / 2) ^ 2 * T (1 / 2) := hfactor hcenter
    _ = 0 := by rw [hL, zero_pow (by decide : 2 ≠ 0), zero_mul]
  exact (orderBound hZ).resolve_left ((hZ.1 _ hcenter).analyticOrderAt_ne_zero.mpr hz)

end Q1Parts

open OMA.S_mo_404462

theorem OMA.solution : type_of% @OMA.S_mo_404462.main := by
  refine ⟨Q1Parts.irreducible, ?_⟩
  let _ : Fact (Irreducible definingPolynomial) := ⟨Q1Parts.irreducible⟩
  obtain ⟨Z, hZ⟩ := Q1Parts.continuation (AdjoinRoot definingPolynomial)
  have ha := hZ.1 (1 / 2 : ℂ) (by norm_num)
  exact ⟨Z, hZ, MO404462Final.double_zero_derivatives ha (Q1Parts.orderTwo hZ)⟩

#print axioms Q1Parts.irreducible
#print axioms Q1Parts.arithmetic
#print axioms Q1Parts.continuation
#print axioms Q1Parts.orderBound
#print axioms Q1Parts.admissible
#print axioms Q1Parts.signedCompletion
#print axioms Q1Parts.squareFactor
#print axioms Q1Parts.orderTwo
#print axioms OMA.solution
