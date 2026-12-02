import IgusaAllTameJMap
import IgusaProjectiveJMap

/-! # The finite map to the j-line on the smooth proper modular quotient -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaAuxiliaryModuli
open scoped MatrixGroups IntermediateField

namespace IgusaAllTame
noncomputable section
variable (K : Type) [Field K] [IsAlgClosed K] (p N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 0 < N) (ht : ¬ p ∣ N) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H)

include hH in
theorem modularJ_transcendental : Transcendental K (modularJ K p N hN ht e H) := by
  apply IgusaProjectiveJMap.transcendental_of_finrank_pos (modularQuotient K p N hN ht e H)
  rw [modularJ_degree K p N hN ht e H hH]
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact H.index_pos

/-- The j-map from the smooth proper quotient, including the two coarse tame levels. -/
def jMap : (modularQuotient K p N hN ht e H).toScheme ⟶ projectiveLine K :=
  IgusaProjectiveJMap.toProjectiveLine _ _ (modularJ_transcendental K p N hN ht e H hH)

instance : IsDominant (jMap K p N hN ht e H hH) := by unfold jMap; infer_instance
instance : IsFinite (jMap K p N hN ht e H hH) := by unfold jMap; infer_instance
instance : (jMap K p N hN ht e H hH).IsOver (Spec (.of K)) := by unfold jMap; infer_instance

@[simp] theorem jMap_coordinate :
    (jMap K p N hN ht e H hH).functionFieldMap ((projectiveLine.functionFieldEquiv K).symm RatFunc.X) =
      modularJ K p N hN ht e H := IgusaProjectiveJMap.toProjectiveLine_coordinate ..

theorem jMap_degree : Module.finrank (jMap K p N hN ht e H hH).functionFieldMap.hom.fieldRange
    (modularQuotient K p N hN ht e H).toScheme.functionField = H.index :=
  (IgusaProjectiveJMap.toProjectiveLine_degree ..).trans (modularJ_degree K p N hN ht e H hH)

/-- The projective j-map version of the gonality inequality in Theorem 7.5. -/
theorem theorem_7_5_jMap :
    (p-1) * Module.finrank (jMap K p N hN ht e H hH).functionFieldMap.hom.fieldRange
      (modularQuotient K p N hN ht e H).toScheme.functionField ≤
      12 * (p^2+1) * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField := by
  rw [jMap_degree]
  exact theorem_7_5 K p N hN ht e H hH

#print axioms theorem_7_5_jMap
#print axioms jMap_coordinate
#print axioms jMap_degree
end
end IgusaAllTame
