import IgusaHurwitzGenusFormula

/-! # Tame gonality bounds at the first positive-genus principal levels -/

open TauCeti IgusaMarkedTower IgusaGonality
open scoped MatrixGroups

namespace IgusaAllTame

noncomputable section

private theorem principalIndex_six : principalIndex 6 = 72 := by
  have H := natCard_SL_fin_two_zmod_mul_prod_primeFactors 6
  rw [← two_mul_principalIndex_eq_card_SL (by decide : 3 ≤ 6)] at H
  have hs : (6 : ℕ).primeFactors = {2, 3} := by
    change (2 * 3 : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide) (by decide)]
    simp [Nat.prime_two, Nat.prime_three]
  rw [hs] at H
  norm_num [Finset.prod_insert] at H
  omega

private theorem principalIndex_seven : principalIndex 7 = 168 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have H := two_mul_principalIndex_eq_card_SL (by decide : 3 ≤ 7)
  rw [natCard_SL_fin_two_zmod] at H
  omega

private theorem principalIndex_eleven : principalIndex 11 = 660 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have H := two_mul_principalIndex_eq_card_SL (by decide : 3 ≤ 11)
  rw [natCard_SL_fin_two_zmod] at H
  omega

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
/-- Every marked tame component satisfies the elementary Riemann–Roch gonality bound. -/
theorem tame_gonality_le_genus_add_one (T : Mark K p N) :
    gonality K T.base.functionField ≤ genus K T.base.functionField + 1 := by
  obtain ⟨P⟩ := Place.nonempty T.base_oneVariable
  have hD : Divisor.degree (Finsupp.single P (1 : ℤ)) = 1 := by
    simp [Divisor.degree_single, P.degree_eq_one_of_isAlgClosed_of_isFunctionField T.base_oneVariable]
  exact gonality_le_genus_add_one T.base_oneVariable isIntegrallyClosedIn_of_isAlgClosed hD

/-- Riemann–Roch gives the strict normalized bound at any level where the cusp count
makes the elementary genus-plus-one bound sufficient. -/
theorem tame_strict_upper_of_genus_formula_and_index (T : Mark K p N)
    (hgenus : 12 * genus K T.base.functionField + 6 * principalCuspCount N = 12 + principalIndex N)
    (hindex : principalIndex N + 48 < 12 * principalCuspCount N) :
    24 * gonality K T.base.functionField < principalIndex N := by
  have h := tame_gonality_le_genus_add_one T
  omega

/-- The strict gonality bound at level six from the genus formula. -/
theorem tame_strict_upper_six_of_interior_unramified (T : Mark K p 6) (h : FiniteJDifferentZero K p) :
    24 * gonality K T.base.functionField < principalIndex 6 := by
  have H := principalIndex_eq_level_mul_cuspCount 6
  rw [principalIndex_six] at H
  apply tame_strict_upper_of_genus_formula_and_index T (tame_genus_formula_of_interior_unramified T h)
  rw [principalIndex_six]
  omega

/-- The strict gonality bound at level seven from the genus formula. -/
theorem tame_strict_upper_seven_of_interior_unramified (T : Mark K p 7) (h : FiniteJDifferentZero K p) :
    24 * gonality K T.base.functionField < principalIndex 7 := by
  have H := principalIndex_eq_level_mul_cuspCount 7
  rw [principalIndex_seven] at H
  apply tame_strict_upper_of_genus_formula_and_index T (tame_genus_formula_of_interior_unramified T h)
  rw [principalIndex_seven]
  omega

/-- The strict gonality bound at level eleven from the genus formula. -/
theorem tame_strict_upper_eleven_of_interior_unramified (T : Mark K p 11) (h : FiniteJDifferentZero K p) :
    24 * gonality K T.base.functionField < principalIndex 11 := by
  have H := principalIndex_eq_level_mul_cuspCount 11
  rw [principalIndex_eleven] at H
  apply tame_strict_upper_of_genus_formula_and_index T (tame_genus_formula_of_interior_unramified T h)
  rw [principalIndex_eleven]
  omega

#print axioms tame_strict_upper_six_of_interior_unramified
#print axioms tame_strict_upper_seven_of_interior_unramified
#print axioms tame_strict_upper_eleven_of_interior_unramified

end

end IgusaAllTame
