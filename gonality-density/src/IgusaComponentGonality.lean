import IgusaComponentDegreeBound
import IgusaWildGonality

/-! # A gonality lower bound on every marked integral Igusa component -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass
namespace IgusaComponentDegreeBound
noncomputable section
universe u

private theorem step {K : Type u} [Field K] {X Y : Scheme.{u}}
    [iX : IsIntegral X] [iY : IsIntegral Y] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    {f : X ⟶ Y} [hf : IsDominant f] [f.IsOver (Spec (.of K))]
    {G : Type} [Group G] {p n : ℕ} (hp : p.Prime)
    (hq : IgusaResidualGalois.IsQuotient f iX iY hf G p)
    (hX : IsFunctionField K X.functionField) (H : NonDescentBound (K := K) f p n)
    (ih : p^n ≤ gonality K Y.functionField) : p^(n+1) ≤ gonality K X.functionField := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  exact IgusaWildDegreeBound.gonality_step hX p n hp hq.fieldExtension.1 H ih

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

/-- The level p^(n+1) of the marked component has gonality at least p^n. -/
def GonalityAt (n : ℕ) : Prop :=
  let x := classifyFullLevel β (closedPoint K)
  let X := IgusaComponentTower.X K N hN hlevel x p n
  let _ : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  let _ : X.Over (Spec (.of K)) := IgusaComponentTower.levelOver K N hN hlevel x p n
  p^n ≤ gonality K X.functionField

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem gonality_of_bounds (H : ∀ n, BoundAt K N hN hlevel p V hss β n) (n : ℕ) :
    GonalityAt K N hN hlevel p V hss β n := by
  let x := classifyFullLevel β (closedPoint K)
  induction n with
  | zero =>
    let _ : IsIntegral (IgusaComponentTower.X K N hN hlevel x p 0) :=
      componentPrimitive_integral K N hN hlevel p V hss β 0
    exact gonality_pos (@IgusaComponentTower.oneVariable K _ N _ hN hlevel x p _ _ 0
      (componentPrimitive_integral K N hN hlevel p V hss β 0))
  | succ n ih =>
    let X := IgusaComponentTower.X K N hN hlevel x p (n+1)
    let Y := IgusaComponentTower.X K N hN hlevel x p n
    let iX : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β (n+1)
    let iY : IsIntegral Y := componentPrimitive_integral K N hN hlevel p V hss β n
    let f : X ⟶ Y := IgusaComponentTower.f K N hN hlevel x p n
    let hf : IsDominant f := IgusaIntegralCover.forget_dominant (componentFamily K N hN hlevel x).curve p
      (componentChar K N hN hlevel x p) n
    let xOver : X.Over (Spec (.of K)) := IgusaComponentTower.levelOver K N hN hlevel x p (n+1)
    let yOver : Y.Over (Spec (.of K)) := IgusaComponentTower.levelOver K N hN hlevel x p n
    let fOver : f.IsOver (Spec (.of K)) := IgusaComponentTower.forget_over K N hN hlevel x p n
    have applyStep := @step K _ X Y iX iY xOver yOver f hf fOver (IgusaOrdinaryCongruence.transitionKernel p n) _
      p n Fact.out
    have quotientStep := applyStep (IgusaComponentFields.transition N hN hlevel p V hss β n)
    have fieldStep := quotientStep (@IgusaComponentTower.oneVariable K _ N _ hN hlevel x p _ _ (n+1) iX)
    have raiseBound := fieldStep (H n)
    have nextBound := raiseBound ih
    -- The kernel checks the two presentations of the component field definitionally.
    -- Elaborating the expected type here eagerly unfolds the entire moduli scheme.
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `nextBound)

/-- A single supersingular point gives uniform gonality growth on its marked integral component. -/
theorem marked_gonality (n : ℕ) : GonalityAt K N hN hlevel p V hss β n :=
  gonality_of_bounds K N hN hlevel p V hss β (marked_bound K N hN hlevel p V hss β) n

end
end IgusaComponentDegreeBound
