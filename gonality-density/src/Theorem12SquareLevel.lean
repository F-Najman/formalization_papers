import Theorem12GammaOneIndex
import Theorem12ComplexQuotient
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.NumberTheory.ModularForms.Degeneracy

/-! # The square-level Γ₁ cover in the complex principal-level bound -/
open ArithmeticFunction CongruenceSubgroup Matrix TauCeti
open scoped MatrixGroups BigOperators

namespace Theorem12
noncomputable section

/-- The projective index of the principal group, with all denominators cleared. -/
theorem twice_principal_index_mul_factor_product (N : ℕ) [NeZero N] (hn : 3 ≤ N) :
    2 * modularIndex (Gamma N) * ∏ q ∈ N.primeFactors, q^2 =
      N^3 * ∏ q ∈ N.primeFactors, (q^2-1) := by
  rw [modularIndex_eq_withCenter, ← show IgusaGonality.principalIndex N = (Gamma N).withCenter.index from rfl,
    IgusaGonality.two_mul_principalIndex_eq_card_SL hn]
  exact natCard_SL_fin_two_zmod_mul_prod_primeFactors N

/-- The projective index ratio for X₁(N²) over X(N) is exactly N. -/
theorem squareLevel_index (N : ℕ) [NeZero N] (hn : 4 ≤ N) :
    modularIndex (Gamma1 (N^2)) = N * modularIndex (Gamma N) := by
  have hn2 : 4 ≤ N^2 := by nlinarith
  have hj := TheoremTwelve.gammaOneJordanIndex_eq_modularIndex (N^2) hn2
  rw [TheoremTwelve.gammaOneJordanIndex, jordanTotient_eq_prod (R := ℚ) 2 (pow_ne_zero _ (NeZero.ne N)),
    Nat.primeFactors_pow N (by decide : 2 ≠ 0)] at hj
  let s := N.primeFactors
  have hq (q : ℕ) (hq : q ∈ s) : 1 ≤ q^2 := by
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    nlinarith
  have hpos : (∏ q ∈ s, (q : ℚ)^2) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero)
  have hprod : (∏ q ∈ s, (1-((q:ℚ)^2)⁻¹)) * (∏ q ∈ s, (q:ℚ)^2) =
      ∏ q ∈ s, (((q^2-1:ℕ):ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hqs
    rw [Nat.cast_sub (hq q hqs), Nat.cast_pow, Nat.cast_one]
    have hne : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hqs).ne_zero
    field_simp
  have hi := congrArg (Nat.cast (R := ℚ)) (twice_principal_index_mul_factor_product N (by omega))
  push_cast only [Nat.cast_mul, Nat.cast_prod, Nat.cast_ofNat, Nat.cast_pow] at hi
  change 2 * (modularIndex (Gamma N) : ℚ) * (∏ q ∈ s, (q:ℚ)^2) =
    (N:ℚ)^3 * ∏ q ∈ s, (((q^2-1:ℕ):ℚ)) at hi
  have hr : (modularIndex (Gamma1 (N^2)) : ℚ) = (N:ℚ) * modularIndex (Gamma N) := by
    apply (mul_left_inj' hpos).mp
    rw [← hj]
    push_cast
    change ((N:ℚ)^2)^2 * (∏ q ∈ s, (1-((q:ℚ)^2)⁻¹)) / 2 * _ = _
    linear_combination ((N:ℚ)^4 / 2) * hprod - (N:ℚ)/2 * hi
  exact_mod_cast hr

#print axioms squareLevel_index
end
end Theorem12
