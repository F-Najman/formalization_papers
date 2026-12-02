import Paper63IgusaDeckCompatibilityTransport

/-! The proper deck actions induce the prescribed affine generator action on rational functions. -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaChartAction IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor
open IgusaFunctionFieldQuotient IgusaResidualGalois IgusaMarkedTower
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaProperTameDescent Paper63IgusaDeckTransport

namespace Paper63
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

universe u

section Marked

variable {K : Type u} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
  [Fact p.Prime] [CharP K p] (T : Mark K p N)

local notation "E" => (componentFamily K N T.tame T.fine T.point).curve
local notation "h" => componentChar K N T.tame T.fine T.point p
local notation "B" => properBase T
local notation "Z[" n "]" => properCover T n
local notation "q[" n "]" => properProjection T n
local notation "s[" n "]" => properStep T n
local notation "r" => (tameCompactification T).p
local notation "j" => (tameCompactification T).j
local notation "κ" => Spec (.of K)

local instance (n : ℕ) : Nonempty (generators E p h n) :=
  componentPrimitive_generatorNonempty K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n

local instance (n : ℕ) : IsSchemeTheoreticallyDominant (fromGeneratorOpen E p h n) :=
  IgusaIntegralCover.generator_dense E p h n

/-- The native affine multiplication action on primitive Igusa generators. -/
abbrev affineIgusaDeck (n : ℕ) :
    (ZMod (p ^ (n + 1)))ˣ →* Aut (Over.mk (T.projection n)) :=
  residualUnits E p h n

/-- The native affine multiplication by units congruent to one at the preceding level. -/
abbrev affineIgusaStepDeck (n : ℕ) :
    IgusaOrdinaryCongruence.transitionKernel p n →* Aut (Over.mk (T.forget n)) :=
  residualTransitionUnits E p h n

private instance properDeck_baseSeparated : IsSeparated (B ↘ κ) :=
  inferInstanceAs (IsSeparated r)

private instance properDeck_coverCurve (n : ℕ) : (Z[n]).IsCurveOver K := by
  have hSmooth : SmoothOfRelativeDimension 1 (q[n] ≫ r) := properPrimitiveCover_smooth K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  exact Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    properPrimitiveCover_proper K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (q[n] ≫ r)⟩

private instance properDeck_coverRegular (n : ℕ) : IsRegular Z[n] :=
  properPrimitiveCover_regular K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n

private instance properDeck_projectionFinite (n : ℕ) : IsFinite q[n] :=
  (lemma71_absolute_degree T n).1

private instance properDeck_stepFinite (n : ℕ) : IsFinite s[n] :=
  (lemma71_step_degree T n).1

private theorem properDeck_stepComp (n : ℕ) : s[n] ≫ q[n] = q[n + 1] := by
  have H := properPrimitiveForget_comp K N T.tame T.fine p T.model.equation
    T.model.supersingular T.marking n
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

private instance properDeck_stepOver (n : ℕ) : (s[n]).IsOver κ := ⟨
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (properDeck_stepComp T n))⟩

local instance : IsDominant j :=
  componentCompactification_dominant K N T.tame T.fine T.point

private abbrev tameOpenFieldMap : (B).functionField →+* T.base.functionField :=
  ((tameCompactification T).j).functionFieldMap.hom

/-- The specified multiplication by Igusa units on the proper cover in Lemma 7.1(a). -/
def properIgusaDeck (n : ℕ) : (ZMod (p ^ (n + 1)))ˣ →* Aut (Over.mk q[n]) :=
  (transportDeckHom q[n] (T.projection n) (properToAffine T n) (tameOpenFieldMap T)
    (properToAffine_projection T n)).comp (affineIgusaDeck T n)

/-- On rational functions, the proper multiplication action is the native primitive
generator action after restriction to the affine tower. -/
theorem properIgusaDeck_onField (n : ℕ) (a : (ZMod (p ^ (n + 1)))ˣ)
    (z : (Z[n]).functionField) :
    properToAffine T n (deckOnField q[n] (properIgusaDeck T n a) z) =
      deckOnField (T.projection n) (affineIgusaDeck T n a) (properToAffine T n z) :=
  transportDeckHom_onField q[n] (T.projection n) (properToAffine T n) (tameOpenFieldMap T)
    (properToAffine_projection T n) (affineIgusaDeck T n a) z

/-- The specified congruence action on the proper step in Lemma 7.1(b). -/
def properIgusaStepDeck (n : ℕ) :
    IgusaOrdinaryCongruence.transitionKernel p n →* Aut (Over.mk s[n]) :=
  (transportDeckHom s[n] (T.forget n) (properToAffine T (n + 1))
    (properToAffine T n).toRingHom (properToAffine_step T n)).comp (affineIgusaStepDeck T n)

/-- On rational functions, the proper step action is the native affine congruence action. -/
theorem properIgusaStepDeck_onField (n : ℕ) (a : IgusaOrdinaryCongruence.transitionKernel p n)
    (z : (Z[n + 1]).functionField) :
    properToAffine T (n + 1) (deckOnField s[n] (properIgusaStepDeck T n a) z) =
      deckOnField (T.forget n) (affineIgusaStepDeck T n a) (properToAffine T (n + 1) z) :=
  transportDeckHom_onField s[n] (T.forget n) (properToAffine T (n + 1))
    (properToAffine T n).toRingHom (properToAffine_step T n) (affineIgusaStepDeck T n a) z

/-- The step action acts through the actual inclusion of the congruence kernel in the upper
level unit group. Inverse pullbacks are identical on the upper proper function field. -/
theorem properIgusaStepDeck_restricts (n : ℕ) (a : IgusaOrdinaryCongruence.transitionKernel p n)
    (z : (Z[n + 1]).functionField) :
    deckOnField s[n] (properIgusaStepDeck T n a) z =
      deckOnField q[n + 1] (properIgusaDeck T (n + 1) a.val) z := by
  apply (properToAffine T (n + 1)).injective
  exact (properIgusaStepDeck_onField T n a z).trans (properIgusaDeck_onField T (n + 1) a.val z).symm

/-- The proper multiplication action is the full absolute deck group. -/
theorem properIgusaDeck_bijective (n : ℕ) : Function.Bijective (properIgusaDeck T n) := by
  have : IsFinite (T.projection n) :=
    (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1
  have hinj : Function.Injective (properIgusaDeck T n) :=
    (transportDeckHom_injective q[n] (T.projection n) (properToAffine T n) (tameOpenFieldMap T)
      (properToAffine_projection T n)).comp (residualUnits_injective_of_nonempty E p h n)
  obtain ⟨a, _⟩ := lemma71_absolute_deckGroup T n
  let : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (Aut (Over.mk q[n])) := Finite.of_equiv _ a.toEquiv
  exact hinj.bijective_of_nat_card_le (Nat.card_congr a.toEquiv).ge

/-- The named congruence action is the full deck group of the proper step. -/
theorem properIgusaStepDeck_bijective (n : ℕ) : Function.Bijective (properIgusaStepDeck T n) := by
  have : IsFinite (T.forget n) := by
    have H := (primitiveForget_finite_flat_degree E p h n).1
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  have hinj : Function.Injective (properIgusaStepDeck T n) :=
    (transportDeckHom_injective s[n] (T.forget n) (properToAffine T (n + 1))
      (properToAffine T n).toRingHom (properToAffine_step T n)).comp
      (residualTransitionUnits_injective_of_nonempty E p h n)
  obtain ⟨a, _⟩ := lemma71_step_deckGroup T n
  let : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (Aut (Over.mk s[n])) := Finite.of_equiv _ a.toEquiv
  exact hinj.bijective_of_nat_card_le (Nat.card_congr a.toEquiv).ge

/-- Invariants of the prescribed proper multiplication are the rational functions of the tame level. -/
theorem properIgusaDeck_fixed (n : ℕ) (z : (Z[n]).functionField) :
    (∀ a, deckOnField q[n] (properIgusaDeck T n a) z = z) ↔
      ∃ w : (B).functionField, (q[n]).functionFieldMap.hom w = z := by
  obtain ⟨e, he⟩ := lemma71_absolute_deckGroup T n
  let P (a : Aut (Over.mk q[n])) : Prop := deckOnField q[n] a z = z
  exact ((properIgusaDeck_bijective T n).2.forall (p := P)).symm.trans
    ((e.surjective.forall (p := P)).trans (he z))

/-- Invariants of the prescribed proper congruence action are the rational functions of the previous level. -/
theorem properIgusaStepDeck_fixed (n : ℕ) (z : (Z[n + 1]).functionField) :
    (∀ a, deckOnField s[n] (properIgusaStepDeck T n a) z = z) ↔
      ∃ w : (Z[n]).functionField, (s[n]).functionFieldMap.hom w = z := by
  obtain ⟨e, he⟩ := lemma71_step_deckGroup T n
  let P (a : Aut (Over.mk s[n])) : Prop := deckOnField s[n] a z = z
  exact ((properIgusaStepDeck_bijective T n).2.forall (p := P)).symm.trans
    ((e.surjective.forall (p := P)).trans (he z))

/-- The affine field action is induced by multiplication on the ordinary generator open. -/
theorem affineIgusaDeck_onGenerators (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) :
    (generatorToResidual E p h n).left ≫ (affineIgusaDeck T n u).asIso.hom.left =
      (generatorUnit E p h n u).left ≫ (generatorToResidual E p h n).left :=
  congrArg (fun t ↦ t.left) (generatorToResidual_residualUnit E p h n u)

#print axioms properIgusaDeck_bijective
#print axioms properIgusaStepDeck_bijective
#print axioms properIgusaDeck_fixed
#print axioms properIgusaStepDeck_fixed
#print axioms affineIgusaDeck_onGenerators
#print axioms properIgusaDeck_onField
#print axioms properIgusaStepDeck_onField
#print axioms properIgusaStepDeck_restricts

end Marked
end
end Paper63
