import DensityMordellLangPureComponentCutHeight
import DensityMordellLangDyadicCoordinateVojta

/-! # Accumulation of the weighted heights of the original cutting equations -/

open Finset MvPolynomial Height

namespace GonalityDensity

variable {k σ ι : Type*} [Field k] [NumberField k] [Fintype ι]

/-- The arithmetic cost of a tuple of projective cutting presentations at
fixed Vojta weights. Each equation is charged only to its own factor. -/
noncomputable def weightedProjectiveCutCost (a : ι → ℕ)
    (Q : ι → List (MvPolynomial σ k)) : ℝ :=
  ∑ i, (a i : ℝ)^2 * (1 + ((Q i).map MvPolynomial.logHeight).sum)

theorem weightedProjectiveCutCost_nonneg (a : ι → ℕ) (Q : ι → List (MvPolynomial σ k)) :
    0 ≤ weightedProjectiveCutCost a Q := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (sq_nonneg _)
  have hl : 0 ≤ ((Q i).map MvPolynomial.logHeight).sum := by
    apply List.sum_nonneg
    simp only [List.mem_map,forall_exists_index,and_imp]
    rintro _ _ _ rfl
    exact MvPolynomial.logHeight_nonneg _
  linarith

theorem weightedProjectiveCutCost_cons [DecidableEq ι] (a : ι → ℕ)
    (Q : ι → List (MvPolynomial σ k)) (j : ι) (G : MvPolynomial σ k) :
    weightedProjectiveCutCost a (Function.update Q j (G :: Q j)) =
      weightedProjectiveCutCost a Q + (a j : ℝ)^2 * G.logHeight := by
  classical
  unfold weightedProjectiveCutCost
  have hsingle : (a j : ℝ)^2*G.logHeight =
      ∑ i : ι, (if i = j then (a j : ℝ)^2*G.logHeight else 0) := by simp
  rw [hsingle,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i; simp; ring
  · simp [hi]

theorem weightedProjectiveCutCost_constant (a : ι → ℕ) (Q : List (MvPolynomial σ k)) :
    weightedProjectiveCutCost a (fun _ ↦ Q) =
      (1 + (Q.map MvPolynomial.logHeight).sum) * ∑ i, (a i : ℝ)^2 := by
  unfold weightedProjectiveCutCost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Dimension descent for the actual lists of projective equations. A local
alternative either bounds one weighted point height or appends a bounded
equation on a factor and decreases the dimension. The resulting constant
is independent of the degree of the auxiliary section and of the weights. -/
theorem one_coordinate_le_of_weighted_cut_descent [DecidableEq ι]
    {State : Type*} (dim : State → ℕ) (cuts : State → ι → List (MvPolynomial σ k))
    (a : ι → ℕ) (h : ι → ℝ) (Δ A B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (step : ∀ t : State,
      (∃ j, (a j : ℝ)^2*h j ≤ A*Δ + B * weightedProjectiveCutCost a (cuts t)) ∨
      ∃ (v : State) (j : ι) (G : MvPolynomial σ k), dim v < dim t ∧
        cuts v = Function.update (cuts t) j (G :: cuts t j) ∧
        (a j : ℝ)^2 * G.logHeight ≤ K * weightedProjectiveCutCost a (cuts t)) (t : State) :
    ∃ j, (a j : ℝ)^2*h j ≤ A*Δ +
      B*(1+K)^(dim t) * weightedProjectiveCutCost a (cuts t) := by
  classical
  have hbase : 1 ≤ 1+K := by linarith
  induction ht : dim t using Nat.strong_induction_on generalizing t with
  | ind l ih =>
    rcases step t with done | ⟨v,j,G,hvt,hcuts,hG⟩
    · obtain ⟨j,hj⟩ := done
      refine ⟨j,hj.trans (add_le_add_right ?_ _)⟩
      apply mul_le_mul_of_nonneg_right _ (weightedProjectiveCutCost_nonneg _ _)
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (one_le_pow₀ (n := l) hbase) hB)
    · obtain ⟨i,hi⟩ := ih (dim v) (ht ▸ hvt) v rfl
      have hbudget : weightedProjectiveCutCost a (cuts v) ≤
          (1+K)*weightedProjectiveCutCost a (cuts t) := by
        rw [hcuts,weightedProjectiveCutCost_cons]
        linarith
      have he : dim v + 1 ≤ l := by omega
      refine ⟨i,hi.trans (add_le_add_right ?_ _)⟩
      calc B*(1+K)^(dim v)*weightedProjectiveCutCost a (cuts v) ≤
              B*(1+K)^(dim v)*((1+K)*weightedProjectiveCutCost a (cuts t)) :=
                mul_le_mul_of_nonneg_left hbudget (mul_nonneg hB (pow_nonneg (zero_le_one.trans hbase) _))
           _ = B*(1+K)^(dim v+1)*weightedProjectiveCutCost a (cuts t) := by rw [pow_succ]; ring
           _ ≤ _ := by
             apply mul_le_mul_of_nonneg_right _ (weightedProjectiveCutCost_nonneg _ _)
             exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase he) hB

end GonalityDensity

#print axioms GonalityDensity.one_coordinate_le_of_weighted_cut_descent
