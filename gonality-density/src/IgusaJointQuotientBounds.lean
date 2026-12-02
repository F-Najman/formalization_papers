import IgusaQuotientTransfer
import IgusaLevelThreeBounds

/-! # Descent of the Section 7 bounds to joint level subgroups -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower
open scoped MatrixGroups IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)
local instance (n : ℕ) : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- For a joint action fixing the diagonal sign, (7.1) follows from the full-cover inequality. -/
theorem joint_quotient_lower (n : ℕ)
    (ρ : LevelGroup p (n+1) N →* ((T.positive n).functionField ≃ₐ[K] (T.positive n).functionField))
    (htriv : ρ (diagonalSign p (n+1) N) = 1) (H : Subgroup (LevelGroup p (n+1) N))
    (hH : diagonalSign p (n+1) N ∈ H) {c b : ℕ}
    (hfull : c*((p^(n+1)).totient*principalIndex N) ≤ b*gonality K (T.positive n).functionField) :
    c*H.index ≤ b*gonality K (IntermediateField.fixedField (H.map ρ)) :=
  transfer_lower_bound (T.oneVariable n) ρ H hfull
    (quotient_degree_index_le ρ H hH htriv (diagonalSign_ne_one T.fine)
      (card_igusa_level_group (Fact.out : p.Prime) T.fine))

/-- The assertion of Proposition 7.6(b) follows for each joint subgroup when pullback
achieves the full gonality in (a). -/
theorem joint_proposition_7_6_b (n : ℕ)
    (ρ : LevelGroup p (n+1) N →* ((T.positive n).functionField ≃ₐ[K] (T.positive n).functionField))
    (htriv : ρ (diagonalSign p (n+1) N) = 1) (H : Subgroup (LevelGroup p (n+1) N))
    (hH : diagonalSign p (n+1) N ∈ H)
    (heq : gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField) :
    gonality K T.base.functionField * H.index ≤ principalIndex N * gonality K (IntermediateField.fixedField (H.map ρ)) := by
  apply T.joint_quotient_lower n ρ htriv H hH
  rw [heq]
  exact (by ring : _ = _).le

end
end IgusaMarkedTower.Mark
