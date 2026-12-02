import Paper63Standalone71Action
import Paper63Standalone71Ordinary
import Paper63Standalone71Pairing
import Paper63Standalone71Supersingular

/-! # Lemma 7.1 on the prescribed Weil-pairing component -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem IgusaFullLevelUniversal
open IgusaMarkedTower IgusaPrincipalMass IgusaProperTameDescent
open IgusaFunctionFieldQuotient IgusaAuxiliaryModuli IgusaOrdinaryScheme NajmanSupersingular

namespace Paper63
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
  [Fact p.Prime] [CharP K p] (T : Mark K p N)

private abbrev EllMark (E : EllipticCurveGeom (Spec (.of K))) (N : ℕ) [NeZero N] :=
  (gamma (Spec (.of K)) N).obj (op (EllObj.mk (Spec (.of K)) (𝟙 _) E))

local notation "B" => properBase T
local notation "Z[" n "]" => properCover T n
local notation "q[" n "]" => properProjection T n
local notation "s[" n "]" => properStep T n
local notation "j" => (tameCompactification T).j
local notation "r" => (tameCompactification T).p

/-- Part (a), for upper exponent (n+1), on the proper tower of the chosen component. -/
def Lemma71PartA (n : ℕ) : Prop :=
  ConnectedSpace B ∧ ConnectedSpace Z[n] ∧
  SmoothOfRelativeDimension 1 r ∧ SmoothOfRelativeDimension 1 (q[n] ≫ r) ∧
  (B).IsProjectiveOver K ∧ (Z[n]).IsProjectiveOver K ∧
  (∃ a : (ZMod (p ^ (n + 1)))ˣ ≃* Aut (Over.mk q[n]), ∀ z : (Z[n]).functionField,
    (∀ g, deckOnField q[n] (a g) z = z) ↔
      ∃ w : (B).functionField, (q[n]).functionFieldMap.hom w = z) ∧
  (IsFinite q[n] ∧ Flat q[n] ∧ ∀ y : B, (q[n]).finrank y = (p ^ (n + 1)).totient) ∧
  (∀ (E : EllipticCurveGeom (Spec (.of K))) (_ : IsGeometricallyOrdinary E p)
    (α : EllMark E N)
    (hα : classifyFullLevel (X := EllObj.mk (Spec (.of K)) (𝟙 _) E) α
      (closedPoint K) ∈ connectedComponent T.point)
    (w : Z[n]), (q[n]) w = j (componentSection T α hα (closedPoint K)) →
      ∃ U : (Z[n]).Opens, w ∈ U ∧ Etale (U.ι ≫ q[n])) ∧
  (∀ (V : WeierstrassCurve K) [V.IsElliptic] (_ : V.IsSupersingular p)
    (β : EllMark V.toEllipticCurveGeom N)
    (hβ : classifyFullLevel β (closedPoint K) ∈ componentOpen K N T.tame T.fine T.point),
    let y : T.base := ⟨classifyFullLevel β (closedPoint K), hβ⟩
    (∃! z : Z[n], (q[n]) z = j y) ∧
    (let _ := properPrimitiveCover_regular K N T.tame T.fine p
      T.model.equation T.model.supersingular T.marking n
     let _ := (q[n]).functionFieldMap.hom.toAlgebra
     ∃ z : CodimensionOnePoint Z[n], (q[n]) z = j y ∧
      ((Z[n]).toPlace (k := K) (z : Z[n])).IsTotallyRamified (B).functionField))

private theorem properStep_comp_projection (n : ℕ) : s[n] ≫ q[n] = q[n + 1] := by
  have H := properPrimitiveForget_comp K N T.tame T.fine p T.model.equation
    T.model.supersingular T.marking n
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

local instance (n : ℕ) : (s[n]).IsOver (Spec (.of K)) := ⟨
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (properStep_comp_projection T n))⟩

/-- Part (b), for upper exponent (n+2), on the proper tower of the chosen component. -/
def Lemma71PartB (n : ℕ) : Prop :=
  Nat.card (IgusaOrdinaryCongruence.transitionKernel p n) = p ∧
  (∃ a : IgusaOrdinaryCongruence.transitionKernel p n ≃* Aut (Over.mk s[n]),
    ∀ z : (Z[n + 1]).functionField,
      (∀ g, deckOnField s[n] (a g) z = z) ↔
        ∃ w : (Z[n]).functionField, (s[n]).functionFieldMap.hom w = z) ∧
  (IsFinite s[n] ∧ Flat s[n] ∧ ∀ y : Z[n], (s[n]).finrank y = p) ∧
  (∀ (V : WeierstrassCurve K) [V.IsElliptic] (_ : V.IsSupersingular p)
    (β : EllMark V.toEllipticCurveGeom N)
    (hβ : classifyFullLevel β (closedPoint K) ∈ componentOpen K N T.tame T.fine T.point),
    let y : T.base := ⟨classifyFullLevel β (closedPoint K), hβ⟩
    HasMarkedRelativePlace K s[n] q[n] (j y) ((p - 1) * p ^ (2 * (n + 2) - 2)))

theorem lemma71_partA (n : ℕ) : Lemma71PartA T n := by
  obtain ⟨hB, hZ⟩ := lemma71_connected T n
  obtain ⟨hBP, hZP⟩ := lemma71_projective T n
  have hBs : SmoothOfRelativeDimension 1 r :=
    componentCompactification_smooth K N T.tame T.fine T.point
  have hZs : SmoothOfRelativeDimension 1 (q[n] ≫ r) := properPrimitiveCover_smooth K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  refine ⟨hB, hZ, hBs, hZs, hBP, hZP, lemma71_absolute_deckGroup T n, lemma71_absolute_degree T n, ?_, ?_⟩
  · intro E hOrd α hα w hw
    exact lemma71_etale_at_ordinary T n hOrd α hα w hw
  · intro V _ hss β hβ
    exact ⟨lemma71_supersingular_unique T V hss β hβ n,
      lemma71_supersingular_totallyRamified T V hss β hβ n⟩

theorem lemma71_partB (n : ℕ) : Lemma71PartB T n := by
  refine ⟨IgusaOrdinaryCongruence.card_transitionKernel p n,
    lemma71_step_deckGroup T n, lemma71_step_degree T n, ?_⟩
  intro V _ hss β hβ
  exact lemma71_step_different T V hss β hβ n

omit [NeZero N] in
/-- Lemma 7.1 with the curve component selected by the given primitive Weil pairing.
The exponent is (n+1) in part (a) and (n+2) in part (b). -/
theorem lemma71_as_stated (h3 : 3 ≤ N) (hpN : ¬ p ∣ N)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    let _ : NeZero N := ⟨by omega⟩
    let hN : (N : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p N)).mpr hpN
    ∃ T : Mark K p N, fullLevelWeilPairing T.model.equation N hN T.marking = ζ ∧
      (∀ (V : WeierstrassCurve K) [V.IsElliptic]
        (β : (gamma (Spec (.of K)) N).obj (op (weierstrassEllObj V))),
        fullLevelWeilPairing V N hN β = ζ ↔
          classifyFullLevel β (closedPoint K) ∈ connectedComponent T.point) ∧
      (∀ n, Lemma71PartA T n) ∧ (∀ n, Lemma71PartB T n) := by
  dsimp only
  have : NeZero N := ⟨by omega⟩
  obtain ⟨T, hT, hs⟩ := lemma71_prescribed_component
    ((not_congr (CharP.cast_eq_zero_iff K p N)).mpr hpN) h3 ζ hζ
  exact ⟨T, hT, hs, lemma71_partA T, lemma71_partB T⟩

#print axioms lemma71_partA
#print axioms lemma71_partB
#print axioms lemma71_as_stated

end
end Paper63
