import IgusaJointActionKernel
import IgusaSchweizer

/-! # Equivariance of a forgetful step in the fine Igusa tower -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaChartAction IgusaFullLevelUniversal IgusaPrimitiveDivisor
open IgusaMarkedTower
open scoped MatrixGroups

namespace IgusaChartAction

noncomputable section

universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- Acting by an upper unit commutes with the primitive forgetful map after
reducing the unit to the lower level. -/
theorem residualUnit_forget (n : ℕ)
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS n)]
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS (n + 1))]
    (u : (ZMod (p ^ (n + 2)))ˣ) :
    residualUnit E p hS (n + 1) u ≫ residualForget E p hS n =
      residualForget E p hS n ≫ residualUnit E p hS n
        (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u) := by
  apply (cancel_mono (residualIncl E p hS n)).mp
  rw [Category.assoc, residualForget_comp, ← Category.assoc, residualUnit_comp,
    Category.assoc, kernelUnits_forget, ← Category.assoc, ← residualForget_comp,
    Category.assoc, ← residualUnit_comp, ← Category.assoc]

end
end IgusaChartAction

namespace IgusaMarkedTower.Mark

noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ}
    [Fact p.Prime] [CharP K p] [NeZero N] (T : Mark K p N)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Pullback along a fine forgetful step is equivariant for units under their
natural reduction. -/
theorem jointFieldAction_unit_forget (n : ℕ) (u : (ZMod (p ^ (n + 2)))ˣ)
    (z : (T.positive n).functionField) :
    T.jointFieldAction T.stable (n + 1) (u, 1) ((T.forget n).functionFieldMap z) =
      (T.forget n).functionFieldMap
        (T.jointFieldAction T.stable n
          (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u, 1) z) := by
  let E := (componentFamily K N T.tame T.fine T.point).curve
  let c := componentChar K N T.tame T.fine T.point p
  let red := ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1)))
  change (T.jointIso T.stable (n + 1) (u, 1)).hom.functionFieldMap
      ((T.forget n).functionFieldMap z) =
    (T.forget n).functionFieldMap ((T.jointIso T.stable n (red u, 1)).hom.functionFieldMap z)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    ← Scheme.Hom.functionFieldMap_comp]
  have H := congrArg (fun t => t.left) (residualUnit_forget E p c n u⁻¹)
  simp only [Over.comp_left, residualForget_left, map_inv] at H
  have hw : (T.jointIso T.stable (n + 1) (u, 1)).hom ≫ T.forget n =
      T.forget n ≫ (T.jointIso T.stable n (red u, 1)).hom := by
    change T.jointMap T.stable (n + 1) (u, 1) ≫ T.forget n =
      T.forget n ≫ T.jointMap T.stable n (red u, 1)
    rw [T.jointMap_unit, T.jointMap_unit]
    dsimp only [Mark.forget, IgusaComponentTower.f, red]
    dsimp only [E, c] at H
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  simp only [hw]

/-- Pullback along a fine forgetful step is equivariant for the joint action,
with reduction on the unit and the same tame change of basis at both levels. -/
theorem jointFieldAction_forget (n : ℕ) (u : (ZMod (p ^ (n + 2)))ˣ)
    (s : SL(2, ZMod N)) (z : (T.positive n).functionField) :
    T.jointFieldAction T.stable (n + 1) (u, s) ((T.forget n).functionFieldMap z) =
      (T.forget n).functionFieldMap
        (T.jointFieldAction T.stable n
          (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u, s) z) := by
  let red := ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1)))
  have ht :
      T.jointFieldAction T.stable (n + 1) (1, s) ((T.forget n).functionFieldMap z) =
        (T.forget n).functionFieldMap (T.jointFieldAction T.stable n (1, s) z) :=
    T.tame_forget n s z
  have hUpper : (u, s) = (u, 1) * (1, s) := by simp
  have hLower : (red u, s) = (red u, 1) * (1, s) := by simp
  change _ = (T.forget n).functionFieldMap (T.jointFieldAction T.stable n (red u, s) z)
  rw [hUpper, hLower, map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    ht, T.jointFieldAction_unit_forget]

#print axioms residualUnit_forget
#print axioms jointFieldAction_unit_forget
#print axioms jointFieldAction_forget

end
end IgusaMarkedTower.Mark
