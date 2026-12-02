import Paper63Standalone71Quotient
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence

/-! # Faithful actions on the proper schemes in Lemma 7.1 -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaFunctionFieldQuotient IgusaResidualGalois
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass IgusaProperTameDescent

namespace Paper63
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

private theorem proper_deckOnField_surjective {K : Type u} [Field K]
    {X Y : RegularProperCurveCat K} (f : X ⟶ Y) :
    Function.Surjective (deckOnField f.hom) := by
  intro e
  let eK : X.toScheme.functionField ≃ₐ[K] X.toScheme.functionField := {
    __ := e.toRingEquiv
    commutes' := fun c ↦ by
      have h := e.commutes (⟨algebraMap K X.toScheme.functionField c,
        RingHom.mem_fieldRange.mpr ⟨algebraMap K Y.toScheme.functionField c,
          f.hom.functionFieldMap_algebraMap K c⟩⟩ : baseField f.hom)
      exact h }
  let F := RegularProperCurveCat.functionFieldFunctor K
  let a : F.obj X ≅ F.obj X :=
    (FunctionFieldCat.isoMk (F := (F.obj X).unop) (G := (F.obj X).unop) eK).op
  let b : X ≅ X := F.preimageIso a
  have hb : F.map b.hom = a.hom := by simp [b]
  have hmap (x : X.toScheme.functionField) : b.hom.hom.functionFieldMap.hom x = e x :=
    DFunLike.congr_fun (congrArg (fun t ↦ t.unop.hom) hb) x
  have hfixed : b.hom ≫ f = f := by
    apply F.map_injective
    apply Quiver.Hom.unop_inj
    apply FunctionFieldCat.hom_ext
    ext x
    change (b.hom.hom ≫ f.hom).functionFieldMap.hom x = _
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply, hmap]
    exact e.commutes (⟨_, RingHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ : baseField f.hom)
  let forget : RegularProperCurveCat K ⥤ Scheme.{u} :=
    { obj := RegularProperCurveCat.toScheme
      map := RegularProperCurveCat.Hom.hom }
  let b' := forget.mapIso b
  have hfixed0 : b'.hom ≫ f.hom = f.hom := congrArg RegularProperCurveCat.Hom.hom hfixed
  have hfixed' : b'.inv ≫ f.hom = f.hom :=
    (congrArg (b'.inv ≫ ·) hfixed0).symm.trans (b'.inv_hom_id_assoc f.hom)
  refine ⟨.of (Over.isoMk b'.symm hfixed'), ?_⟩
  ext x
  exact hmap x

private theorem proper_deckGroup_of_isQuotient {K : Type u} [Field K]
    {X Y : RegularProperCurveCat K} (f : X ⟶ Y) [IsSeparated f.hom]
    {G : Type} [Group G] {d : ℕ}
    (H : IsQuotient f.hom inferInstance inferInstance inferInstance G d) :
    ∃ a : G ≃* Aut (Over.mk f.hom), ∀ z : X.toScheme.functionField,
      (∀ g, deckOnField f.hom (a g) z = z) ↔
        ∃ w : Y.toScheme.functionField, f.hom.functionFieldMap.hom w = z := by
  obtain ⟨_, _, e, he⟩ := H
  let i := MulEquiv.ofBijective (deckOnField f.hom)
    ⟨deckOnField_injective f.hom, proper_deckOnField_surjective f⟩
  refine ⟨e.trans i.symm, fun z ↦ ?_⟩
  have hi (g : G) : deckOnField f.hom (i.symm (e g)) = e g :=
    i.apply_symm_apply (e g)
  simpa only [MulEquiv.trans_apply, hi] using he z

variable {K : Type u} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
  [Fact p.Prime] [CharP K p] (T : Mark K p N)

local notation "B" => properBase T
local notation "Z[" n "]" => properCover T n
local notation "q[" n "]" => properProjection T n
local notation "s[" n "]" => properStep T n
local notation "r" => (tameCompactification T).p

private def properBaseCurve : RegularProperCurveCat K := by
  have : SmoothOfRelativeDimension 1 r := componentCompactification_smooth K N T.tame T.fine T.point
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 _
  have : IsRegular B := IsRegular.of_smooth r
  have : (B).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    inferInstanceAs (IsProper r), topologicalKrullDim_eq_of_smoothOfRelativeDimension r⟩
  exact .of B

private def properCoverCurve (n : ℕ) : RegularProperCurveCat K := by
  have : IsRegular Z[n] := properPrimitiveCover_regular K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  have : SmoothOfRelativeDimension 1 (q[n] ≫ r) := properPrimitiveCover_smooth K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  have : (Z[n]).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    properPrimitiveCover_proper K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (q[n] ≫ r)⟩
  exact .of Z[n]

/-- The selected tame curve and each positive Igusa curve are projective. -/
theorem lemma71_projective (n : ℕ) : (B).IsProjectiveOver K ∧ (Z[n]).IsProjectiveOver K := by
  let X := properBaseCurve T
  let Y := properCoverCurve T n
  exact ⟨inferInstanceAs (X.toScheme.IsProjectiveOver K),
    inferInstanceAs (Y.toScheme.IsProjectiveOver K)⟩

/-- The unit group acts faithfully on the actual proper scheme over the tame base,
and the pullbacks from the base are exactly its invariant rational functions. -/
theorem lemma71_absolute_deckGroup (n : ℕ) :
    ∃ a : (ZMod (p ^ (n + 1)))ˣ ≃* Aut (Over.mk q[n]), ∀ z : (Z[n]).functionField,
      (∀ g, deckOnField q[n] (a g) z = z) ↔ ∃ w : (B).functionField, (q[n]).functionFieldMap.hom w = z := by
  let f : properCoverCurve T n ⟶ properBaseCurve T := ⟨q[n]⟩
  have : IsFinite q[n] := (lemma71_absolute_degree T n).1
  have : IsSeparated f.hom := inferInstanceAs (IsSeparated q[n])
  exact proper_deckGroup_of_isQuotient f (lemma71_absolute_quotient T n)

private theorem properStep_projection_comp (n : ℕ) : s[n] ≫ q[n] = q[n + 1] := by
  have H := properPrimitiveForget_comp K N T.tame T.fine p T.model.equation
    T.model.supersingular T.marking n
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

/-- The order-p kernel acts faithfully on the actual upper scheme over the
previous positive level, whose rational functions are the invariant functions. -/
theorem lemma71_step_deckGroup (n : ℕ) :
    ∃ a : IgusaOrdinaryCongruence.transitionKernel p n ≃* Aut (Over.mk s[n]),
      ∀ z : (Z[n + 1]).functionField,
        (∀ g, deckOnField s[n] (a g) z = z) ↔
          ∃ w : (Z[n]).functionField, (s[n]).functionFieldMap.hom w = z := by
  have : (s[n]).IsOver (Spec (.of K)) := ⟨(Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ r) (properStep_projection_comp T n))⟩
  let f : properCoverCurve T (n + 1) ⟶ properCoverCurve T n := ⟨s[n]⟩
  have : IsFinite s[n] := (lemma71_step_degree T n).1
  have : IsSeparated f.hom := inferInstanceAs (IsSeparated s[n])
  exact proper_deckGroup_of_isQuotient f (lemma71_step_quotient T n)

#print axioms lemma71_projective
#print axioms lemma71_absolute_deckGroup
#print axioms lemma71_step_deckGroup

end
end Paper63
