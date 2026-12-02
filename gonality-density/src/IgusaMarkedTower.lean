import IgusaCountedCenters

/-! # The tower on the component through a marked supersingular elliptic curve -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass
open scoped IntermediateField
namespace IgusaMarkedTower
noncomputable section
universe u

def MarkingOf {K : Type u} [Field K] {p : ℕ} (N : ℕ) [NeZero N] (s : SupersingularModel K p) :=
  (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) s.equation.toEllipticCurveGeom))

/-- A supersingular point with full tame marking, fixing a component of the modular curve. -/
structure Mark (K : Type u) [Field K] (p N : ℕ) [NeZero N] where
  tame : (N : K) ≠ 0
  fine : 3 ≤ N
  representative : (s : SupersingularModel K p) × MarkingOf N s

namespace Mark
variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

abbrev model := T.representative.1
abbrev marking : MarkingOf N T.model := T.representative.2
abbrev point := classifyFullLevel (N := N) (X := EllObj.mk (Spec (.of K)) (𝟙 _) T.model.equation.toEllipticCurveGeom) T.marking (closedPoint K)
abbrev base := component K N T.tame T.fine T.point
/-- The project notation indexes positive levels by n, with Igusa order p^(n+1). -/
abbrev positive (n : ℕ) := IgusaComponentTower.X K N T.tame T.fine T.point p n
abbrev projection (n : ℕ) : T.positive n ⟶ T.base := componentPrimitiveMap K N T.tame T.fine T.point p n
abbrev forget (n : ℕ) : T.positive (n+1) ⟶ T.positive n := by
  let result := IgusaComponentTower.f K N T.tame T.fine T.point p n
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `result)
abbrev inclusion : T.base ⟶ fullLevelScheme K N := componentInclusion K N T.tame T.fine T.point
abbrev baseMap : T.base ⟶ Spec (.of K) := T.inclusion ≫ (fullLevelSchemeOver K N T.tame T.fine).hom

instance base_integral : IsIntegral T.base := component_integral K N T.tame T.fine T.point
instance positive_integral (n : ℕ) : IsIntegral (T.positive n) :=
  componentPrimitive_integral K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n
instance base_over : T.base.Over (Spec (.of K)) := ⟨T.baseMap⟩
instance positive_over (n : ℕ) : (T.positive n).Over (Spec (.of K)) := ⟨T.projection n ≫ T.baseMap⟩
instance projection_over (n : ℕ) : (T.projection n).IsOver (Spec (.of K)) := ⟨rfl⟩
instance projection_dominant (n : ℕ) : IsDominant (T.projection n) :=
  IgusaIntegralCover.dominant _ p (componentChar K N T.tame T.fine T.point p) n
instance forget_dominant (n : ℕ) : IsDominant (T.forget n) :=
  IgusaIntegralCover.forget_dominant (componentFamily K N T.tame T.fine T.point).curve p (componentChar K N T.tame T.fine T.point p) n
instance forget_over (n : ℕ) : (T.forget n).IsOver (Spec (.of K)) :=
  IgusaComponentTower.forget_over K N T.tame T.fine T.point p n
instance positive_separated (n : ℕ) : (T.positive n).IsSeparated := by
  let _ : IsAffine T.base := component_affine K N T.tame T.fine T.point
  let _ : IsFinite (T.projection n) := (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1
  let _ : IsAffine (T.positive n) := isAffine_of_isAffineHom (T.projection n)
  infer_instance

theorem oneVariable (n : ℕ) : IsFunctionField K (T.positive n).functionField :=
  @IgusaComponentTower.oneVariable K _ N _ T.tame T.fine T.point p _ _ n (T.positive_integral n)

theorem quotient (n : ℕ) : IgusaResidualGalois.IsQuotient (T.projection n)
    (T.positive_integral n) T.base_integral (T.projection_dominant n)
    (ZMod (p^(n+1)))ˣ (p^(n+1)).totient := by
  have H := IgusaComponentFields.absolute N T.tame T.fine p T.model.equation T.model.supersingular T.marking n
  exact H

theorem stepQuotient (n : ℕ) : IgusaResidualGalois.IsQuotient (T.forget n)
    (T.positive_integral (n+1)) (T.positive_integral n) (T.forget_dominant n)
    (IgusaOrdinaryCongruence.transitionKernel p n) p :=
  IgusaComponentFields.transition N T.tame T.fine p T.model.equation T.model.supersingular T.marking n

omit [IsAlgClosed K] in
theorem forget_projection (n : ℕ) : T.forget n ≫ T.projection n = T.projection (n+1) :=
  Over.w (IgusaChartAction.residualForget (componentFamily K N T.tame T.fine T.point).curve p (componentChar K N T.tame T.fine T.point p) n)

/-- All geometric supersingular centers on this component, with every full tame marking allowed. -/
def SupersingularPointsOn := {y : fullLevelScheme K N // y ∈ componentOpen K N T.tame T.fine T.point ∧
  ∃ (s : SupersingularModel K p) (α : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) s.equation.toEllipticCurveGeom))),
      classifyFullLevel α (closedPoint K) = y}

theorem finite_points : Finite T.SupersingularPointsOn := by
  apply IgusaCountedCenters.finite_of_wild (T.forget 0) (T.projection 1 ≫ T.inclusion)
    (fun z : T.SupersingularPointsOn => z.val) Subtype.val_injective p 0 Fact.out (T.oneVariable 0) (T.stepQuotient 0)
  intro z
  obtain ⟨s,α,h⟩ := z.property.2
  rw [← h]
  exact @IgusaTransportedPlace.wild_center K _ _ N _ T.tame T.fine p _ _ s.equation _ s.supersingular α T.point
    (by rw [h]; exact z.property.1) 0 (T.positive_integral 0) (T.positive_integral 1)

end Mark
end
end IgusaMarkedTower
