import IgusaNormalizedQuotientGonality
import IgusaTameRefinementGonality

/-! # Proposition 7.6(b) at tame multiples of four -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower
open scoped MatrixGroups

namespace IgusaAllTame

variable (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {N : ℕ} (hN : 0 < N) (ht : ¬ p ∣ N)

/-- The rational level-four component supplies the tame gonality bound for the
canonical presentation at all of its tame multiples. -/
theorem presentation_tame_upper_of_four_dvd (h4 : 4 ∣ N) :
    24 * presentationBaseGonality K p hN ht ≤ principalIndex N := by
  let : NeZero (presentationLevel p N) :=
    ⟨by unfold presentationLevel; split_ifs <;> omega⟩
  have h4N := Nat.le_of_dvd hN h4
  have hM : presentationLevel p N = N := by
    simp [presentationLevel, show 3 ≤ N by omega]
  have h4M : 4 ∣ presentationLevel p N := by rwa [hM]
  rw [← congrArg principalIndex hM]
  exact IgusaAuxiliaryDescent.tame_upper_of_four_dvd (presentationMark K p N hN ht) h4M

/-- Proposition 7.6(b) for the canonical proper modular quotient at tame multiples of
four in every odd prime characteristic. -/
theorem proposition_7_6_b_of_four_dvd (h4 : 4 ∣ N) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) :
    presentationBaseGonality K p hN ht * H.index ≤
      principalIndex N * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField :=
  proposition_7_6_b K p hN ht (Nat.le_of_dvd hN h4) e H hH
    (presentation_tame_upper_of_four_dvd K p hN ht h4)

/-- The ordinary index bound for any subgroup at a tame multiple of four. -/
theorem modularQuotient_gonality_of_four_dvd (h4 : 4 ∣ N) (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    presentationBaseGonality K p hN ht * H.index ≤
      2 * principalIndex N * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField :=
  modularQuotient_gonality_of_tame_bound K p hN ht (Nat.le_of_dvd hN h4) e H
    (presentation_tame_upper_of_four_dvd K p hN ht h4)

#print axioms presentation_tame_upper_of_four_dvd
#print axioms proposition_7_6_b_of_four_dvd
#print axioms modularQuotient_gonality_of_four_dvd

end IgusaAllTame
