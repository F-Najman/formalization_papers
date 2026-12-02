import IgusaProperStep
import IgusaProperStepRelativePlace
import IgusaComponentTower
import IgusaComponentWildDifferent

/-! # The wild different on the actual marked proper Igusa transition -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaChartAction IgusaPrincipalMass IgusaPrimitiveChart

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) (n : ℕ)

local notation "x" => (classifyFullLevel β) (closedPoint K)
local notation "S" => component K N hN hlevel x
local notation "E" => EllObj.curve (componentFamily K N hN hlevel x)
local notation "h" => componentChar K N hN hlevel x p
local notation "C" => componentCompactification K N hN hlevel x
local notation "Z[" r "]" => properPrimitiveCover K N hN hlevel p V hss β r
local notation "q[" r "]" => properPrimitiveCoverMap K N hN hlevel p V hss β r
local notation "X[" r "]" => componentPrimitive K N hN hlevel x p r
local notation "f[" r "]" => componentPrimitiveMap K N hN hlevel x p r
local notation "B[" r "]" => IgusaComponentTower.B K N hN hlevel x p r
local notation "l[" r "]" => IgusaComponentTower.j K N hN hlevel x p r
local notation "t" => primitiveForget E p h n
local notation "s" => properPrimitiveForget K N hN hlevel p V hss β n
local notation "b" => markedComponentPoint K N hN hlevel V β

omit [IsAlgClosed K] in
private theorem baseQS : QuasiSeparatedSpace (C).Xbar := by
  have : IsNoetherian (C).Xbar := isNoetherian_of_finiteType (C).p
  infer_instance

private theorem properOneVariable (r : ℕ) :
    let _ := properPrimitiveCover_integral K N hN hlevel p V hss β r
    let _ : (Z[r]).Over (Spec (.of K)) := ⟨q[r] ≫ (C).p⟩
    IsFunctionField K (Z[r]).functionField := by
  have : IsIntegral Z[r] := properPrimitiveCover_integral K N hN hlevel p V hss β r
  let _ : (Z[r]).Over (Spec (.of K)) := ⟨q[r] ≫ (C).p⟩
  have : IsRegular Z[r] := properPrimitiveCover_regular K N hN hlevel p V hss β r
  have : SmoothOfRelativeDimension 1 (q[r] ≫ (C).p) :=
    properPrimitiveCover_smooth K N hN hlevel p V hss β r
  have : (Z[r]).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    properPrimitiveCover_proper K N hN hlevel p V hss β r,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (q[r] ≫ (C).p)⟩
  exact Scheme.IsCurveOver.isFunctionField

omit [IsAlgClosed K] in
private theorem affineChart_center (r : ℕ) [IsLocalRing B[r]] :
    f[r] (l[r] (closedPoint B[r])) = b :=
  Subtype.ext (IgusaComponentTower.j_center K N hN hlevel x p r)

private abbrev properOver (r : ℕ) : (Z[r]).Over (Spec (.of K)) := ⟨q[r] ≫ (C).p⟩

private theorem properForget_over :
    let _ := properOver K N hN hlevel p V hss β (n + 1)
    let _ := properOver K N hN hlevel p V hss β n
    (s).IsOver (Spec (.of K)) := by
  let _ := properOver K N hN hlevel p V hss β (n + 1)
  let _ := properOver K N hN hlevel p V hss β n
  constructor
  apply (Category.assoc s q[n] (C).p).symm.trans
  exact congrArg (· ≫ (C).p) (properPrimitiveForget_comp K N hN hlevel p V hss β n)

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On consecutive actual proper primitive covers, the marked upper place restricts
to the marked lower place, is rational and totally ramified, and has the computed
wild different exponent. -/
theorem properPrimitiveForget_markedRelativePlace :
    @HasMarkedRelativePlace K _ Z[n + 1] Z[n] (C).Xbar
      (properPrimitiveCover_integral K N hN hlevel p V hss β (n + 1))
      (properPrimitiveCover_integral K N hN hlevel p V hss β n)
      (properOver K N hN hlevel p V hss β (n + 1)) (properOver K N hN hlevel p V hss β n)
      s (properPrimitiveForget_dominant K N hN hlevel p V hss β n)
      (properForget_over K N hN hlevel p V hss β n) q[n] ((C).j b)
      ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) := by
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
  -- The kernel checks the aliases for the branch rings and their chart maps.
  let a : B[n] ⟶ B[n + 1] := by
    have r := (primitiveForget (IgusaComponentBranch.family K N hN hlevel x) p
      (IgusaComponentBranch.charLocal K N hN hlevel x p) n).appTop
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)
  have Ha : l[n + 1] ≫ t = Spec.map a ≫ l[n] := by
    have r := IgusaComponentTower.j_forget K N hN hlevel x p n
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)
  let d := (p - 1) * p ^ (n + 1) * p ^ (n + 1)
  have HaD : let _ : Algebra B[n] B[n + 1] := a.hom.toAlgebra
      DvrDifferent B[n] B[n + 1] d := by
    have r := (IgusaComponentBranch.wild_different K N hN hlevel p V hss β n).unpack
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)
  let _ : Algebra B[n] B[n + 1] := a.hom.toAlgebra
  have Hcert : DvrDifferent B[n] B[n + 1] d := HaD
  let _ := Hcert.lowerDomain
  let _ := Hcert.upperDomain
  let _ := Hcert.lowerDvr
  let _ := Hcert.upperDvr
  have hB := affineChart_center K N hN hlevel p V β n
  have hA := affineChart_center K N hN hlevel p V β (n + 1)
  have hu (z z' : Z[n]) (hz : q[n] z = (C).j b) (hz' : q[n] z' = (C).j b) : z = z' := by
    obtain ⟨_, _, huni⟩ := properPrimitiveCover_unique_branch K N hN hlevel p V hss β n
    exact (huni _ hz).trans (huni _ hz').symm
  have r := @coverNormalizationMapOf_markedRelativePlace K _ _ X[n + 1] X[n] S (C).Xbar
    hI' hI hQ f[n + 1] f[n] (C).j t hdom (primitiveForget_comp_base E p h n)
    hf' hf ht _ (f[n + 1] ≫ m) hmA (f[n] ≫ m) hmB (C).p
    B[n] B[n + 1] l[n] (IgusaComponentTower.j_dominant K N hN hlevel x p n)
    (IgusaComponentTower.j_preimmersion K N hN hlevel x p n)
    l[n + 1] (IgusaComponentTower.j_dominant K N hN hlevel x p (n + 1))
    (IgusaComponentTower.j_preimmersion K N hN hlevel x p (n + 1)) a Ha d
  have fA := properOneVariable K N hN hlevel p V hss β (n + 1)
  have fB := properOneVariable K N hN hlevel p V hss β n
  have H := r HaD (by
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `fA))
    (by
      run_tac Lean.Elab.Tactic.withMainContext do
        (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `fB))
    b hB hA (by
      run_tac Lean.Elab.Tactic.withMainContext do
        (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `hu))
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

#print axioms properPrimitiveForget_markedRelativePlace

end

end IgusaFullLevelUniversal
