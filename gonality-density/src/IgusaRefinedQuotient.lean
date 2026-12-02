import IgusaPrincipalSignQuotient
/-! # Proper quotient models under tame refinement with a compatible marking -/
open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli
namespace IgusaAuxiliaryCurve
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p A B N : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero A] [NeZero B] (S : Mark K p B) (hAB : A ∣ B) (hA : (A : K) ≠ 0) (h3A : 3 ≤ A)
    (hNA : N ∣ A)

local notation "T" => reduceMark S hAB hA h3A
local notation "hs" => Theorem12.tameComponent_stable S

/-- Refining the fine tame marking while retaining the same subgroup gives a
ground-field equivalence of quotient fields. -/
def refinementFieldEquiv (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    quotientField T hNA e H ≃ₐ[K] quotientField S (hNA.trans hAB) e H := by
  let J := H.comap (tameReduction p e hNA)
  have he : J.comap (tameReduction p e hAB) = H.comap (tameReduction p e (hNA.trans hAB)) :=
    comap_tameReduction_comp hNA hAB H
  cases e with
  | zero =>
    exact (IgusaAuxiliaryDescent.tame_refinement S hAB hA h3A _).trans
      (IntermediateField.equivOfEq (congrArg (fun D => IntermediateField.fixedField
        (Subgroup.map (S.tameFieldAction hs) D)) he))
  | succ n =>
    exact (IgusaAuxiliaryOrdinary.positive_refinement S hAB hA h3A n _).trans
      (IntermediateField.equivOfEq (congrArg (fun D => IntermediateField.fixedField
        (Subgroup.map (S.jointFieldAction hs n) D)) he))

/-- Gonality is invariant under refinement on the two smooth proper models. -/
theorem refinement_gonality (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    gonality K (quotientCurve T hNA e H).toScheme.functionField =
      gonality K (quotientCurve S (hNA.trans hAB) e H).toScheme.functionField := by
  rw [(quotientCurveFunctionField T hNA e H).gonality_eq,
    (quotientCurveFunctionField S (hNA.trans hAB) e H).gonality_eq]
  exact (refinementFieldEquiv S hAB hA h3A hNA e H).gonality_eq

#print axioms refinement_gonality
end
end IgusaAuxiliaryCurve
