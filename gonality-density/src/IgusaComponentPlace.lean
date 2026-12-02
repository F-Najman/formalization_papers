import IgusaComponentTower
import IgusaComponentWildDifferent
import IgusaComponentPlaceAdapter

/-! # The place of the wild Igusa step at a marked supersingular point -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaChartAction IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass IgusaPrimitiveChart

namespace IgusaComponentPlace

noncomputable section

universe u

section Marked

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
/-- Each wild step is totally ramified at the marked supersingular branch. The
upper place is rational, restricts to the preceding marked branch, and has
different exponent given by the square of the relevant Frobenius power. -/
theorem wild_place (n : ℕ) :
    let x := classifyFullLevel β (closedPoint K)
    let Y := IgusaComponentTower.X K N hN hlevel x p n
    let X := IgusaComponentTower.X K N hN hlevel x p (n + 1)
    let f : X ⟶ Y := IgusaComponentTower.f K N hN hlevel x p n
    let B : Type u := IgusaComponentTower.B K N hN hlevel x p n
    let C : Type u := IgusaComponentTower.B K N hN hlevel x p (n + 1)
    let iY : IsIntegral Y := componentPrimitive_integral K N hN hlevel p V hss β n
    let iX : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
    let hf : IsDominant f := IgusaIntegralCover.forget_dominant
      (componentFamily K N hN hlevel x).curve p (componentChar K N hN hlevel x p) n
    let jB : Spec (.of B) ⟶ Y := IgusaComponentTower.j K N hN hlevel x p n
    let jC : Spec (.of C) ⟶ X := IgusaComponentTower.j K N hN hlevel x p (n + 1)
    @HasWildPlace K _ X Y iX iY
      (IgusaComponentTower.levelOver K N hN hlevel x p (n + 1))
      (IgusaComponentTower.levelOver K N hN hlevel x p n) B C _ _
      f hf (IgusaComponentTower.forget_over K N hN hlevel x p n)
      jB (IgusaComponentTower.j_dominant K N hN hlevel x p n)
      (IgusaComponentTower.j_preimmersion K N hN hlevel x p n)
      jC (IgusaComponentTower.j_dominant K N hN hlevel x p (n + 1))
      (IgusaComponentTower.j_preimmersion K N hN hlevel x p (n + 1))
      ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) := by
  let x := classifyFullLevel β (closedPoint K)
  let S := component K N hN hlevel x
  let A₀ : CommRingCat.{u} := IgusaComponentBranch.stalkBase K N x
  let A : Type u := A₀
  let aRing : CommRing A := @CommRingCat.instCommRingObjForgetRingHomCarrier A₀
  let _ : CommRing A := aRing
  let g : Spec (.of A) ⟶ S := IgusaComponentBranch.localMap K N hN hlevel x
  let F : EllipticCurveGeom S := (componentFamily K N hN hlevel x).curve
  let E := F.baseChange g
  let Q : FamilyPullback E F g := FamilyPullback.canonical F g
  let hS := componentChar K N hN hlevel x p
  let hred : IsReduced S := inferInstanceAs (IsReduced (component K N hN hlevel x))
  let hg := IgusaComponentBranch.localMap_dominant K N hN hlevel x
  let hq := IgusaComponentBranch.localMap_qc K N hN hlevel x
  let hi := IgusaComponentBranch.localMap_preimmersion K N hN hlevel x
  let iY := componentPrimitive_integral K N hN hlevel p V hss β n
  let iX := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
  let hf := IgusaIntegralCover.forget_dominant F p hS n
  let m := componentInclusion K N hN hlevel x ≫ (fullLevelSchemeOver K N hN hlevel).hom
  let hm := component_smooth K N hN hlevel x
  have H := IgusaComponentBranch.wild_different K N hN hlevel p V hss β n
  have r := @hasWildPlace_of_familyPullback_of_smoothBase K _ _ S hred A aRing g hg hq hi
    F E Q p _ hS n iY iX hf m hm H
  -- The kernel checks the component aliases without expanding them during elaboration.
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)

#print axioms wild_place

end Marked

end

end IgusaComponentPlace
