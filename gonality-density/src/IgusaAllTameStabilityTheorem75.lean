import IgusaAllTameExactMass
import Theorem12GeometricReduction

/-! # Theorem 7.5 using the geometric principal bound of Theorem 1.2 -/

open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower
open scoped MatrixGroups IntermediateField

namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
variable (T : Mark K p N)

private theorem principal_tame_lower_bound :
    (p - 1) * principalIndex N ≤ 12 * (p^2 + 1) * gonality K T.base.functionField := by
  simpa only [Theorem12.modularIndex_eq_withCenter] using Theorem12.principal_geometric_gonality T

/-- Theorem 7.5 for the joint invariants on every marked geometric component
at positive Igusa level. -/
theorem theorem_7_5_positive (n : ℕ) (H : Subgroup (LevelGroup p (n+1) N))
    (hH : diagonalSign p (n+1) N ∈ H) :
    (p - 1) * H.index ≤
      12 * (p^2 + 1) * gonality K (T.jointFixed (Theorem12.tameComponent_stable T) n H) := by
  let hs := Theorem12.tameComponent_stable T
  apply T.joint_quotient_lower n (T.jointFieldAction hs n) (T.jointFieldAction_sign hs n) H hH
  apply full_gonality_lower_bound (T.baseImage n) (T.oneVariable n) (Fact.out : p.Prime).two_le
    (T.baseImage_degree n) (by simpa only [T.baseImage_gonality] using principal_tame_lower_bound T)
  exact fun z _ h => (T.mem_baseImage n).mpr (T.descent_of_count (exact_component_mass T).ge n h)

/-- Theorem 7.5 on every marked geometric component at Igusa exponent zero. -/
theorem theorem_7_5_tame (H : Subgroup (LevelGroup p 0 N)) (hH : diagonalSign p 0 N ∈ H) :
    (p - 1) * H.index ≤
      12 * (p^2 + 1) * gonality K (T.tameFixed (Theorem12.tameComponent_stable T) H) :=
  T.tame_quotient_lower (Theorem12.tameComponent_stable T) H hH (principal_tame_lower_bound T)

#print axioms theorem_7_5_positive
#print axioms theorem_7_5_tame

end
end IgusaAllTame
