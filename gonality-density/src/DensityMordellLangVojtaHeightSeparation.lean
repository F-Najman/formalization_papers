import DensityMordellLangVojtaWeights

/-!
# Separation of rapidly growing points in one height direction
-/

open Finset
open scoped InnerProductSpace

namespace GonalityDensity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The total weighted squared height with each adjacent pair counted once. -/
def vojtaWeightedTupleHeight (n : ℕ) (a : ℕ → ℕ) (x : ℕ → E) : ℝ :=
  ∑ i ∈ range n, (‖(a i : ℝ) • x i‖ ^ 2 + ‖(a (i + 1) : ℝ) • x (i + 1)‖ ^ 2)

/-- The sum of squared heights of the weighted adjacent differences. -/
def vojtaWeightedDifferenceHeight (n : ℕ) (a : ℕ → ℕ) (x : ℕ → E) : ℝ :=
  ∑ i ∈ range n, ‖(a i : ℝ) • x i - (a (i + 1) : ℝ) • x (i + 1)‖ ^ 2

/-- The corresponding sum for the weights themselves, including endpoints. -/
def vojtaAdjacentWeightSquareSum (n : ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range n, ((a i : ℝ) ^ 2 + (a (i + 1) : ℝ) ^ 2)

set_option maxHeartbeats 650000 in
/-- A tuple of large vectors with rapidly growing norms in a narrow cone
admits integer weights contradicting the indicated weighted height lower bound. -/
theorem exists_weights_violating_vojta_height_lower_bound
    (n C : ℕ) (A B : ℝ) (x : ℕ → E)
    (hn : 0 < n) (hC : 0 < C) (hA : 0 ≤ A)
    (hSize : A + 1 ≤ (C : ℝ) ^ 2)
    (hPos : ∀ i ≤ n, 0 < ‖x i‖)
    (hLarge : ∀ i ≤ n, 4 * B ≤ ‖x i‖ ^ 2)
    (hGrowth : ∀ i < n, (C : ℝ) * ‖x i‖ ≤ ‖x (i + 1)‖)
    (hAngle : ∀ i < n,
      (1 - 1 / (16 * (A + 1))) * ‖x i‖ * ‖x (i + 1)‖ ≤ ⟪x i, x (i + 1)⟫_ℝ) :
    ∃ a : ℕ → ℕ, a n = 1 ∧ (∀ i ≤ n, 0 < a i) ∧
      (∀ i < n, (C : ℝ) ≤ (a i : ℝ) / (a (i + 1) : ℝ)) ∧
      A * vojtaWeightedDifferenceHeight n a x + B * vojtaAdjacentWeightSquareSum n a <
        vojtaWeightedTupleHeight n a x := by
  let c := 16 * (A + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : c ≤ 16 * (C : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hSize (by positivity)
  obtain ⟨a, haEnd, haPos, haGrowth, _, _, haUpper⟩ :=
    exists_vojta_weights n C c x hc hC hcC hPos hGrowth hAngle
  let D := vojtaWeightedDifferenceHeight n a x
  let S := vojtaWeightedTupleHeight n a x
  let W := vojtaAdjacentWeightSquareSum n a
  have hD : 0 ≤ D := by
    unfold D vojtaWeightedDifferenceHeight
    exact sum_nonneg (fun i _ ↦ sq_nonneg _)
  have hAD : 4 * (A * D) ≤ S := by
    change (c / 4) * D ≤ S at haUpper
    have hCoeff : 4 * A ≤ c / 4 := by dsimp [c]; linarith
    exact (mul_assoc 4 A D).symm ▸
      (mul_le_mul_of_nonneg_right hCoeff hD).trans haUpper
  have hOne (i : ℕ) (hi : i ≤ n) : (4 * B) * (a i : ℝ) ^ 2 ≤ ‖(a i : ℝ) • x i‖ ^ 2 := by
    rw [norm_smul, Real.norm_natCast, mul_pow, mul_comm ((4 * B))]
    exact mul_le_mul_of_nonneg_left (hLarge i hi) (sq_nonneg _)
  have hBW : 4 * (B * W) ≤ S := by
    rw [← mul_assoc]
    unfold W S vojtaAdjacentWeightSquareSum vojtaWeightedTupleHeight
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_add]
    have hi' := mem_range.mp hi
    exact add_le_add (hOne i hi'.le) (hOne (i + 1) hi')
  have hS : 0 < S := by
    unfold S vojtaWeightedTupleHeight
    apply sum_pos' (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine ⟨0, mem_range.mpr hn, add_pos_of_pos_of_nonneg ?_ (sq_nonneg _)⟩
    have hz : 0 < ‖(a 0 : ℝ) • x 0‖ := by
      rw [norm_smul, Real.norm_natCast]
      exact mul_pos (by exact_mod_cast haPos 0 (Nat.zero_le n)) (hPos 0 (Nat.zero_le n))
    exact sq_pos_of_pos hz
  exact ⟨a, haEnd, haPos, haGrowth, by
    change A * D + B * W < S
    linarith only [hAD, hBW, hS]⟩

#print axioms exists_weights_violating_vojta_height_lower_bound

end
end GonalityDensity
