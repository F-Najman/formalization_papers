import IgusaFullLevelUniversalIgusaCover
import IgusaProperStepComparison

/-!
# Proper models of the primitive Igusa transitions
-/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass IgusaPrimitiveChart IsLocalRing

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section Modular

theorem primitiveForget_comp_base {S : Scheme.{u}} (E : EllipticCurveGeom S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    primitiveForget E p hS n ≫ IgusaPrimitiveDivisor.structureMap E p hS n =
      IgusaPrimitiveDivisor.structureMap E p hS (n + 1) := by
  unfold primitiveForget IgusaPrimitiveDivisor.structureMap
  rw [← Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc]
  exact congrArg (fun g ↦ _ ≫ g) (Over.w (IgusaOrdinaryScheme.step E p hS (n + 1)).hom.hom.hom)

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) (n : ℕ)

local notation "x" => (classifyFullLevel β) (closedPoint K)
local notation "A" => component K N hN hlevel x
local notation "E" => EllObj.curve (componentFamily K N hN hlevel x)
local notation "h" => componentChar K N hN hlevel x p
local notation "C" => componentCompactification K N hN hlevel x
local notation "Z[" r "]" => properPrimitiveCover K N hN hlevel p V hss β r
local notation "q[" r "]" => properPrimitiveCoverMap K N hN hlevel p V hss β r
local notation "X[" r "]" => componentPrimitive K N hN hlevel x p r
local notation "t" => primitiveForget E p h n
local notation "f[" r "]" => componentPrimitiveMap K N hN hlevel x p r

omit [IsAlgClosed K] in
private theorem baseQS : QuasiSeparatedSpace (C).Xbar := by
  have : IsNoetherian (C).Xbar := isNoetherian_of_finiteType (C).p
  infer_instance

set_option maxHeartbeats 1300000 in
/-- The proper transition is induced by the actual affine Verschiebung forgetful map. -/
def properPrimitiveForget : Z[n + 1] ⟶ Z[n] := by
  have hI : IsIntegral X[n] := componentPrimitive_integral K N hN hlevel p V hss β n
  have hI' : IsIntegral X[n + 1] := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
  have hQ : QuasiSeparatedSpace (C).Xbar := baseQS K N hN hlevel V β
  have hdom : IsDominant t := IgusaIntegralCover.forget_dominant E p h n
  have r := @coverNormalizationMapOf _ _ _ _ hI' hI hQ f[n + 1] f[n] (C).j t hdom
    (primitiveForget_comp_base E p h n)
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)

local notation "T" => properPrimitiveForget K N hN hlevel p V hss β n

set_option maxHeartbeats 1300000 in
@[reassoc]
theorem properPrimitiveForget_comp : T ≫ q[n] = q[n + 1] := by
  have hI : IsIntegral X[n] := componentPrimitive_integral K N hN hlevel p V hss β n
  have hI' : IsIntegral X[n + 1] := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
  have hQ : QuasiSeparatedSpace (C).Xbar := baseQS K N hN hlevel V β
  have hdom : IsDominant t := IgusaIntegralCover.forget_dominant E p h n
  have r := @coverNormalizationMapOf_comp _ _ _ _ hI' hI hQ f[n + 1] f[n] (C).j t hdom
    (primitiveForget_comp_base E p h n)
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)

/-- The transition of normalized proper Igusa covers is finite. -/
theorem properPrimitiveForget_finite :
    IsFinite (properPrimitiveForget K N hN hlevel p V hss β n) := by
  have : IsFinite q[n] := properPrimitiveCover_finite K N hN hlevel p V hss β n
  have : IsFinite (T ≫ q[n]) := by
    rw [properPrimitiveForget_comp]
    exact properPrimitiveCover_finite K N hN hlevel p V hss β (n + 1)
  exact IsFinite.of_comp T q[n]

/-- The point upstairs over the marked supersingular point is the unique preimage
of the marked point downstairs under the proper transition. -/
theorem properPrimitiveForget_unique_branch :
    let b := (C).j (markedComponentPoint K N hN hlevel V β)
    ∀ z : Z[n], q[n] z = b →
      ∃! w : Z[n + 1], properPrimitiveForget K N hN hlevel p V hss β n w = z := by
  dsimp only
  intro z hz
  obtain ⟨w, hw, hwu⟩ := properPrimitiveCover_unique_branch K N hN hlevel p V hss β (n + 1)
  obtain ⟨v, _, hvu⟩ := properPrimitiveCover_unique_branch K N hN hlevel p V hss β n
  have hcomp (u : Z[n + 1]) : q[n] (T u) = q[n + 1] u :=
    congrArg (fun (g : Z[n + 1] ⟶ (C).Xbar) ↦ g u)
      (properPrimitiveForget_comp K N hN hlevel p V hss β n)
  refine ⟨w, (hvu _ ((hcomp w).trans hw)).trans (hvu z hz).symm, fun w' hw' ↦ ?_⟩
  exact hwu w' ((hcomp w').symm.trans ((congrArg q[n] hw').trans hz))

set_option maxHeartbeats 1000000 in
theorem properPrimitiveForget_dominant : IsDominant T := by
  have hI : IsIntegral X[n] := componentPrimitive_integral K N hN hlevel p V hss β n
  have hI' : IsIntegral X[n + 1] := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
  have hQ : QuasiSeparatedSpace (C).Xbar := baseQS K N hN hlevel V β
  have hdom : IsDominant t := IgusaIntegralCover.forget_dominant E p h n
  have r := coverNormalizationMapOf_dominant f[n + 1] f[n] (C).j t
    (primitiveForget_comp_base E p h n)
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)

/-- The canonical normalization map whose source and target are viewed as the
actual proper primitive covers. -/
theorem properPrimitiveForget_eq_normalizationMapOf :
    let _ := componentPrimitive_integral K N hN hlevel p V hss β n
    let _ := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
    let _ := baseQS K N hN hlevel V β
    let _ := IgusaIntegralCover.forget_dominant E p h n
    HEq T (coverNormalizationMapOf f[n + 1] f[n] (C).j t (primitiveForget_comp_base E p h n)) := by
  have r := HEq.rfl (a := T)
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)

include hss in
/-- Over the affine base, the canonical proper transition is the normalization
of the actual Verschiebung forgetful map. -/
abbrev properPrimitiveForget_interior :=
  @coverNormalizationInterior_natural X[n + 1] X[n] A (C).Xbar
    (componentPrimitive_integral K N hN hlevel p V hss β (n + 1))
    (componentPrimitive_integral K N hN hlevel p V hss β n)
    (baseQS K N hN hlevel V β) f[n + 1] f[n] (C).j t
    (IgusaIntegralCover.forget_dominant E p h n) (primitiveForget_comp_base E p h n)
    (primitiveForget_finite_flat_degree E p h n).1
    (componentPrimitive_finite_flat K N hN hlevel x p (n + 1)).1
    (componentPrimitive_finite_flat K N hN hlevel x p n).1 inferInstance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The pullback on function fields of the proper transition is the pullback of
the actual affine forgetful map under the normalization isomorphisms. -/
theorem properPrimitiveForget_functionField :
    let _ := componentPrimitive_integral K N hN hlevel p V hss β n
    let _ := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
    let _ := properPrimitiveCover_integral K N hN hlevel p V hss β n
    let _ := properPrimitiveCover_integral K N hN hlevel p V hss β (n + 1)
    let _ := IgusaIntegralCover.forget_dominant E p h n
    let _ := properPrimitiveForget_dominant K N hN hlevel p V hss β n
    ∃ (eA : (X[n + 1]).functionField ≅ (Z[n + 1]).functionField)
      (eB : (X[n]).functionField ≅ (Z[n]).functionField),
      (t).functionFieldMap ≫ eA.hom = eB.hom ≫ (T).functionFieldMap := by
  let m := (componentInclusion K N hN hlevel x) ≫ (fullLevelSchemeOver K N hN hlevel).hom
  have hm : LocallyOfFiniteType m := (component_finiteType_quasiSeparated K N hN hlevel x).1
  have hI : IsIntegral X[n] := componentPrimitive_integral K N hN hlevel p V hss β n
  have hI' : IsIntegral X[n + 1] := componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
  have hQ : QuasiSeparatedSpace (C).Xbar := baseQS K N hN hlevel V β
  have hdom : IsDominant t := IgusaIntegralCover.forget_dominant E p h n
  have hf : IsFinite f[n] := (componentPrimitive_finite_flat K N hN hlevel x p n).1
  have hf' : IsFinite f[n + 1] := (componentPrimitive_finite_flat K N hN hlevel x p (n + 1)).1
  have ht : IsFinite t := (primitiveForget_finite_flat_degree E p h n).1
  have hmA : LocallyOfFiniteType (f[n + 1] ≫ m) := inferInstance
  have hmB : LocallyOfFiniteType (f[n] ≫ m) := inferInstance
  have r := coverNormalizationMapOf_functionField f[n + 1] f[n] (C).j t
    (primitiveForget_comp_base E p h n) (f[n + 1] ≫ m) (f[n] ≫ m)
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)


#print axioms properPrimitiveForget_finite
#print axioms properPrimitiveForget_unique_branch
#print axioms properPrimitiveForget_eq_normalizationMapOf
#print axioms properPrimitiveForget_interior
#print axioms properPrimitiveForget_functionField

end Modular

end

end IgusaFullLevelUniversal
