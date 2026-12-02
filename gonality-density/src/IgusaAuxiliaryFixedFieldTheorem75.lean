import IgusaAuxiliaryFixedField
import IgusaAuxiliaryLevelGroup
import IgusaAllTameStabilityTheorem75

/-! # Theorem 7.5 on the invariant tower of a chosen fine-level presentation

The small-level field is obtained from the marked field at `M` by taking the
invariants of the kernel of reduction to `N`. The two stages of taking invariants
are compared by inclusion into that marked field. The construction uses a single
choice of marked presentation throughout.
-/

open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower
open scoped IntermediateField

namespace IgusaMarkedTower.Mark

noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p M N : ℕ}
variable [Fact p.Prime] [CharP K p] [NeZero M] (T : Mark K p M)

local notation "stable" => Theorem12.tameComponent_stable T

/-- The positive Igusa field at the reduced tame level in the marked presentation. -/
abbrev auxiliaryPositiveField (hNM : N ∣ M) (n : ℕ) :=
  IgusaAuxiliaryFixedField.kernelFixed (tameReduction p (n+1) hNM)
    (T.jointFieldAction stable n)

/-- The tame field at the reduced level in the marked presentation. -/
abbrev auxiliaryTameField (hNM : N ∣ M) :=
  IgusaAuxiliaryFixedField.kernelFixed (tameReduction p 0 hNM) (T.tameFieldAction stable)

/-- The induced small-level group action at positive Igusa exponent. -/
def auxiliaryPositiveAction (hNM : N ∣ M) (n : ℕ) :
    LevelGroup p (n+1) N →*
      (T.auxiliaryPositiveField hNM n ≃ₐ[K] T.auxiliaryPositiveField hNM n) :=
  IgusaAuxiliaryFixedField.quotientAction (tameReduction p (n+1) hNM)
    (T.jointFieldAction stable n) (tameReduction_surjective p (n+1) hNM)

/-- The induced small-level group action at Igusa exponent zero. -/
def auxiliaryTameAction (hNM : N ∣ M) :
    LevelGroup p 0 N →* (T.auxiliaryTameField hNM ≃ₐ[K] T.auxiliaryTameField hNM) :=
  IgusaAuxiliaryFixedField.quotientAction (tameReduction p 0 hNM)
    (T.tameFieldAction stable) (tameReduction_surjective p 0 hNM)

/-- Small-level positive invariants identify with the marked positive fixed field
of the pulled-back subgroup. -/
def auxiliaryPositiveFixedEquiv (hNM : N ∣ M) (n : ℕ)
    (H : Subgroup (LevelGroup p (n+1) N)) :
    IntermediateField.fixedField (H.map (T.auxiliaryPositiveAction hNM n)) ≃ₐ[K]
      T.jointFixed stable n (H.comap (tameReduction p (n+1) hNM)) :=
  IgusaAuxiliaryFixedField.fixedFieldEquiv (tameReduction p (n+1) hNM)
    (T.jointFieldAction stable n) (tameReduction_surjective p (n+1) hNM) H

/-- Small-level tame invariants identify with the marked tame fixed field
of the pulled-back subgroup. -/
def auxiliaryTameFixedEquiv (hNM : N ∣ M) (H : Subgroup (LevelGroup p 0 N)) :
    IntermediateField.fixedField (H.map (T.auxiliaryTameAction hNM)) ≃ₐ[K]
      T.tameFixed stable (H.comap (tameReduction p 0 hNM)) :=
  IgusaAuxiliaryFixedField.fixedFieldEquiv (tameReduction p 0 hNM)
    (T.tameFieldAction stable) (tameReduction_surjective p 0 hNM) H

/-- Theorem 7.5 at positive exponent for the reduced-level quotient in a chosen
fine-level presentation. -/
theorem auxiliary_theorem_7_5_positive (hNM : N ∣ M) (n : ℕ)
    (H : Subgroup (LevelGroup p (n+1) N)) (hH : diagonalSign p (n+1) N ∈ H) :
    (p-1)*H.index ≤
      12*(p^2+1)*gonality K (IntermediateField.fixedField (H.map (T.auxiliaryPositiveAction hNM n))) := by
  have hb := IgusaAllTame.theorem_7_5_positive T n (H.comap (tameReduction p (n+1) hNM))
    ((diagonalSign_mem_comap_tameReduction hNM H).2 hH)
  rwa [tameReduction_index_comap hNM H, ← (T.auxiliaryPositiveFixedEquiv hNM n H).gonality_eq] at hb

/-- Theorem 7.5 at exponent zero for the reduced-level quotient in a chosen
fine-level presentation. -/
theorem auxiliary_theorem_7_5_tame (hNM : N ∣ M) (H : Subgroup (LevelGroup p 0 N))
    (hH : diagonalSign p 0 N ∈ H) :
    (p-1)*H.index ≤
      12*(p^2+1)*gonality K (IntermediateField.fixedField (H.map (T.auxiliaryTameAction hNM))) := by
  have hb := IgusaAllTame.theorem_7_5_tame T (H.comap (tameReduction p 0 hNM))
    ((diagonalSign_mem_comap_tameReduction hNM H).2 hH)
  rwa [tameReduction_index_comap hNM H, ← (T.auxiliaryTameFixedEquiv hNM H).gonality_eq] at hb

#print axioms auxiliaryPositiveAction
#print axioms auxiliaryTameAction
#print axioms auxiliaryPositiveFixedEquiv
#print axioms auxiliaryTameFixedEquiv
#print axioms auxiliary_theorem_7_5_positive
#print axioms auxiliary_theorem_7_5_tame

end

end IgusaMarkedTower.Mark
