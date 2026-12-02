import IgusaFourCount
import IgusaTameAction

/-! # Transport of supersingular centers under a change of level-four basis -/
open AlgebraicGeometry CategoryTheory IsLocalRing Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaPrincipalMass IgusaMarkedTower
open scoped MatrixGroups
namespace IgusaLevelFour
noncomputable section
variable (K : Type) [Field K] (p : ℕ) (h4 : (4 : K) ≠ 0)
variable (g : GL (Fin 2) (ZMod 4))
private abbrev e := schemeIso (N := 4) h4 (by decide) g

private abbrev markedEquation (s : SupersingularModel K p) : EllObj (Spec (.of K)) :=
  EllObj.mk (Spec (.of K)) (𝟙 _) s.equation.toEllipticCurveGeom

private def markCenter {s : SupersingularModel K p} (α : MarkingOf 4 s) :
    fullLevelScheme K 4 :=
  (classifyFullLevel (X := markedEquation K p s) α : Spec (.of K) ⟶ fullLevelScheme K 4)
    (closedPoint K)

private theorem maps_center {y : fullLevelScheme K 4} (hy : IsLevelFourSupersingularCenter K p y) :
    IsLevelFourSupersingularCenter K p ((e K h4 g).hom y) := by
  obtain ⟨s, α, hα⟩ := hy
  let β : MarkingOf 4 s := changeMark (E := markedEquation K p s) g α
  have he := classify_changeMark (K := K) (N := 4) (E := markedEquation K p s)
    h4 (by decide) g α
  have hc : markCenter K p (s := s) β = (e K h4 g).hom (markCenter K p (s := s) α) :=
    congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K 4 ↦ m (closedPoint K)) he
  exact ⟨s, β, hc.trans (congrArg (e K h4 g).hom hα)⟩

/-- A change of basis bijects the supersingular centers on the two components. -/
def centersEquivChangeMark (x : fullLevelScheme K 4) :
    LevelFourSupersingularCenters K p x ≃ LevelFourSupersingularCenters K p ((e K h4 g).hom x) := by
  let h := Scheme.homeoOfIso (e K h4 g)
  apply Equiv.subtypeEquiv h.toEquiv
  intro y
  change (y ∈ connectedComponent x ∧ _) ↔ (h y ∈ connectedComponent (h x) ∧ _)
  rw [← h.image_connectedComponent, h.injective.mem_set_image]
  apply and_congr_right
  intro _
  constructor
  · exact maps_center K p h4 g
  · intro hy
    have H := maps_center K p h4 g⁻¹ hy
    change IsLevelFourSupersingularCenter K p (h.symm (h y)) at H
    simpa only [Homeomorph.symm_apply_apply] using H

#print axioms centersEquivChangeMark
end
end IgusaLevelFour
