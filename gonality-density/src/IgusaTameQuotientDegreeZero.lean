import IgusaNormalizedQuotientGonality

/-! # The tame-exponent case of Proposition 7.6(b) at every fine level -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower IgusaAuxiliaryCurve
open scoped MatrixGroups IntermediateField

namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [Fact p.Prime] [CharP K p]

theorem tame_presentation_quotient_bound [NeZero M] (T : Mark K p M)
    (hNM : N ∣ M) (H : Subgroup (LevelGroup p 0 N)) (hH : diagonalSign p 0 N ∈ H) :
    gonality K T.base.functionField * H.index ≤
      principalIndex M * gonality K (quotientCurve T hNM 0 H).toScheme.functionField := by
  rw [(quotientCurveFunctionField T hNM 0 H).gonality_eq, ← tameReduction_index_comap hNM H]
  exact T.tame_proposition_7_6_b (Theorem12.tameComponent_stable T) _
    ((diagonalSign_mem_comap_tameReduction hNM H).mpr hH)

variable (K p) (hN : 0 < N) (ht : ¬ p ∣ N)

private local instance chosenLevelNeZero : NeZero (presentationLevel p N) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

/-- At exponent zero the normalized lower bound holds for every fine retained tame level. -/
theorem proposition_7_6_b_tame (h3 : 3 ≤ N) (H : Subgroup (LevelGroup p 0 N))
    (hH : diagonalSign p 0 N ∈ H) :
    presentationBaseGonality K p hN ht * H.index ≤
      principalIndex N * gonality K (modularQuotient K p N hN ht 0 H).toScheme.functionField := by
  have he : presentationLevel p N = N := by simp [presentationLevel, h3]
  have hNM : N ∣ presentationLevel p N := by rw [he]
  have hb := tame_presentation_quotient_bound (presentationMark K p N hN ht) hNM H hH
  rw [congrArg principalIndex he] at hb
  exact hb

#print axioms proposition_7_6_b_tame
end
end IgusaAllTame
