import IgusaAuxiliaryOrdinary
import IgusaAuxiliaryLevelGroup
import IgusaTameQuotientBounds

/-! # Transport of the marked Igusa tower along a tame forgetful map -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaFullLevelUniversal IgusaPrimitiveChart IgusaPrimitiveDivisor
open IgusaChartAction IgusaOrdinaryScheme IgusaGonality IgusaMarkedTower
open scoped MatrixGroups IntermediateField

namespace IgusaAuxiliaryOrdinary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 50000

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N M : ℕ}
    [Fact p.Prime] [CharP K p] [NeZero N] [NeZero M]
    (T : Mark K p M) (U : Mark K p N)

abbrev markedFamily {J : ℕ} [NeZero J] (V : Mark K p J) :=
  componentFamily K J V.tame V.fine V.point

private abbrev markedChar {J : ℕ} [NeZero J] (V : Mark K p J) :=
  componentChar K J V.tame V.fine V.point p

variable (f : markedFamily T ⟶ markedFamily U)

abbrev tameProjection : T.base ⟶ U.base := f.base

/-- The map of marked positive Igusa levels along a pointed tame family map. -/
def positiveProjection (n : ℕ) : T.positive n ⟶ U.positive n :=
  primitiveProjection ⟨f.total, f.isPullback, f.zero_total⟩ p (markedChar U) n

omit [IsAlgClosed K] in
theorem positiveProjection_isPullback (n : ℕ) :
    IsPullback (positiveProjection T U f n) (T.projection n) (U.projection n) (tameProjection T U f) :=
  primitiveProjection_isPullback ⟨f.total, f.isPullback, f.zero_total⟩ p (markedChar U) n

omit [IsAlgClosed K] in
theorem positiveProjection_forget (n : ℕ) :
    positiveProjection T U f (n + 1) ≫ U.forget n =
      T.forget n ≫ positiveProjection T U f n :=
  primitiveProjection_forget ⟨f.total, f.isPullback, f.zero_total⟩ p (markedChar U) n

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem markedFamily_structureMap {J : ℕ} [NeZero J] (V : Mark K p J) :
    (markedFamily V).structureMap = V.baseMap := by
  change V.inclusion ≫ (universalFamily K J V.tame V.fine).structureMap = V.baseMap
  rw [universalFamily_structureMap]

instance tameProjection_over : (tameProjection T U f).IsOver (Spec (.of K)) := ⟨by
  change tameProjection T U f ≫ U.baseMap = T.baseMap
  rw [← markedFamily_structureMap U, ← markedFamily_structureMap T]
  exact f.base_structureMap⟩

instance positiveProjection_over (n : ℕ) : (positiveProjection T U f n).IsOver
    (Spec (.of K)) := ⟨by
  change positiveProjection T U f n ≫ U.projection n ≫ U.baseMap = T.projection n ≫ T.baseMap
  rw [← Category.assoc, (positiveProjection_isPullback T U f n).w, Category.assoc,
    show tameProjection T U f ≫ U.baseMap = T.baseMap from (tameProjection_over T U f).1]⟩

instance positiveProjection_finite [IsFinite (tameProjection T U f)] (n : ℕ) :
    IsFinite (positiveProjection T U f n) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (positiveProjection_isPullback T U f n).flip ‹_›

instance positiveProjection_flat [Flat (tameProjection T U f)] (n : ℕ) : Flat (positiveProjection T U f n) :=
  MorphismProperty.of_isPullback (P := @Flat) (positiveProjection_isPullback T U f n).flip ‹_›

instance positiveProjection_surjective [Surjective (tameProjection T U f)] (n : ℕ) :
    Surjective (positiveProjection T U f n) :=
  MorphismProperty.of_isPullback (P := @Surjective) (positiveProjection_isPullback T U f n).flip ‹_›

instance tameProjection_dominant [Surjective (tameProjection T U f)] :
    IsDominant (tameProjection T U f) := ⟨(tameProjection T U f).surjective.denseRange⟩

instance positiveProjection_dominant [Surjective (tameProjection T U f)] (n : ℕ) :
    IsDominant (positiveProjection T U f n) := ⟨(positiveProjection T U f n).surjective.denseRange⟩

instance positiveProjection_etale [Etale (tameProjection T U f)] (n : ℕ) :
    Etale (positiveProjection T U f n) :=
  MorphismProperty.of_isPullback (P := @Etale) (positiveProjection_isPullback T U f n).flip ‹_›

/-- The extension degree at positive Igusa level is the degree of the tame projection. -/
theorem positiveProjection_fieldDegree [IsFinite (tameProjection T U f)] [Flat (tameProjection T U f)] [Surjective (tameProjection T U f)]
    (n : ℕ) :
    Module.finrank ((positiveProjection T U f n).functionFieldAlgHom K).fieldRange
      (T.positive n).functionField =
    Module.finrank ((tameProjection T U f).functionFieldAlgHom K).fieldRange T.base.functionField := by
  let y := genericPoint (U.positive n)
  exact ((positiveProjection T U f n).finrank_eq_finrank_fieldRange_functionFieldMap y).symm.trans <|
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ (positiveProjection_isPullback T U f n).flip y).trans
      ((tameProjection T U f).finrank_eq_finrank_fieldRange_functionFieldMap (U.projection n y))

private abbrev tameFamilyAction {J : ℕ} [NeZero J] (V : Mark K p J) (hs : V.Stable)
    (g : SL(2, ZMod J)) : markedFamily V ⟶ markedFamily V :=
  componentFamilyMap V.tame V.fine V.point hs g

private abbrev tameActionPullback {J : ℕ} [NeZero J] (V : Mark K p J) (hs : V.Stable)
    (g : SL(2, ZMod J)) : FamilyPullback (markedFamily V).curve (markedFamily V).curve
      (tameFamilyAction V hs g).base :=
  let a := tameFamilyAction V hs g
  ⟨a.total, a.isPullback, a.zero_total⟩

private instance generators_dense {J : ℕ} [NeZero J] (V : Mark K p J) (n : ℕ) :
    IsSchemeTheoreticallyDominant (fromGeneratorOpen (markedFamily V).curve p (markedChar V) n) :=
  @IgusaIntegralCover.generator_dense V.base (markedFamily V).curve p _ (markedChar V) n
    (V.positive_integral n)
    (componentPrimitive_generatorNonempty K J V.tame V.fine p
      V.model.equation V.model.supersingular V.marking n)

/-- An equivariant pointed tame comparison lifts to the joint action on the
existing positive Igusa schemes. -/
theorem positiveProjection_jointMap_of_family (hs : T.Stable) (ht : U.Stable) (n : ℕ)
    (g : LevelGroup p (n+1) M) (g' : LevelGroup p (n+1) N) (hu : g.1 = g'.1)
    (h : tameFamilyAction T hs g.2 ≫ f =
      f ≫ tameFamilyAction U ht g'.2) :
    T.jointMap hs n g ≫ positiveProjection T U f n =
      positiveProjection T U f n ≫ U.jointMap ht n g' := by
  let P : FamilyPullback (markedFamily T).curve (markedFamily U).curve f.base :=
    ⟨f.total, f.isPullback, f.zero_total⟩
  let A := tameActionPullback T hs g.2
  let B := tameActionPullback U ht g'.2
  have H := primitiveProjection_square A P P B p (markedChar U)
    (congrArg EllObj.Hom.base h) (congrArg EllObj.Hom.total h) n
  let := generators_dense T n
  let := generators_dense U n
  have hv := primitiveProjection_unit P p (markedChar U) n g.1⁻¹
  have huv : g.1⁻¹ = g'.1⁻¹ := congrArg Inv.inv hu
  change ((residualUnit (markedFamily T).curve p (markedChar T) n g.1⁻¹).left ≫
      primitiveProjection A p (markedChar T) n) ≫ primitiveProjection P p (markedChar U) n =
    primitiveProjection P p (markedChar U) n ≫ (residualUnit (markedFamily U).curve p (markedChar U) n g'.1⁻¹).left ≫
      primitiveProjection B p (markedChar U) n
  calc
    _ = (residualUnit (markedFamily T).curve p (markedChar T) n g.1⁻¹).left ≫
        (primitiveProjection P p (markedChar U) n ≫ primitiveProjection B p (markedChar U) n) := by
      rw [Category.assoc, H]
    _ = _ := by rw [← Category.assoc, ← hv, Category.assoc, huv]

/-- Rational-function pullback along the marked comparison intertwines the actual
joint field actions. -/
theorem positiveProjection_jointFieldAction_of_family [Surjective (tameProjection T U f)]
    (hs : T.Stable) (ht : U.Stable) (n : ℕ) (g : LevelGroup p (n+1) M)
    (g' : LevelGroup p (n+1) N) (hu : g.1 = g'.1)
    (h : tameFamilyAction T hs g.2 ≫ f =
      f ≫ tameFamilyAction U ht g'.2)
    (x : (U.positive n).functionField) :
    T.jointFieldAction hs n g ((positiveProjection T U f n).functionFieldAlgHom K x) =
      (positiveProjection T U f n).functionFieldAlgHom K
        (U.jointFieldAction ht n g' x) := by
  change (T.jointIso hs n g).hom.functionFieldMap ((positiveProjection T U f n).functionFieldMap x) =
    (positiveProjection T U f n).functionFieldMap
      ((U.jointIso ht n g').hom.functionFieldMap x)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    ← Scheme.Hom.functionFieldMap_comp]
  have hw : (T.jointIso hs n g).hom ≫ positiveProjection T U f n =
      positiveProjection T U f n ≫ (U.jointIso ht n g').hom :=
    positiveProjection_jointMap_of_family T U f hs ht n g g' hu h
  simp only [hw]

/-- An equivariant pointed tame comparison lifts to the joint action on the
existing positive Igusa schemes. -/
theorem positiveProjection_jointMap (hs : T.Stable) (ht : U.Stable) (n : ℕ)
    (hNM : N ∣ M) (g : LevelGroup p (n+1) M)
    (h : tameFamilyAction T hs g.2 ≫ f =
      f ≫ tameFamilyAction U ht (tameReduction p (n+1) hNM g).2) :
    T.jointMap hs n g ≫ positiveProjection T U f n =
      positiveProjection T U f n ≫ U.jointMap ht n (tameReduction p (n+1) hNM g) :=
  positiveProjection_jointMap_of_family T U f hs ht n g _ rfl h

/-- Rational-function pullback along the marked comparison intertwines the actual
joint field actions. -/
theorem positiveProjection_jointFieldAction [Surjective (tameProjection T U f)]
    (hs : T.Stable) (ht : U.Stable) (n : ℕ) (hNM : N ∣ M) (g : LevelGroup p (n+1) M)
    (h : tameFamilyAction T hs g.2 ≫ f =
      f ≫ tameFamilyAction U ht (tameReduction p (n+1) hNM g).2)
    (x : (U.positive n).functionField) :
    T.jointFieldAction hs n g ((positiveProjection T U f n).functionFieldAlgHom K x) =
      (positiveProjection T U f n).functionFieldAlgHom K
        (U.jointFieldAction ht n (tameReduction p (n+1) hNM g) x) :=
  positiveProjection_jointFieldAction_of_family T U f hs ht n g _ rfl h x

section TameAction

/-- Forgetting the Igusa generator intertwines the joint action with the tame action. -/
theorem projection_jointMap (hs : T.Stable) (n : ℕ) (g : LevelGroup p (n+1) M) :
    T.jointMap hs n g ≫ T.projection n =
      T.projection n ≫ componentMap T.tame T.fine T.point hs g.2 := by
  let A := tameActionPullback T hs g.2
  let := generators_dense T n
  let w := (residualUnit (markedFamily T).curve p (markedChar T) n g.1⁻¹)
  have hu : w.left ≫ T.projection n = T.projection n := Over.w w
  have ht : primitiveProjection A p (markedChar T) n ≫ T.projection n =
      T.projection n ≫ componentMap T.tame T.fine T.point hs g.2 :=
    (primitiveProjection_isPullback A p (markedChar T) n).w
  change (w.left ≫ primitiveProjection A p (markedChar T) n) ≫ T.projection n = _
  rw [Category.assoc, ht, ← Category.assoc, hu]

end TameAction

#print axioms positiveProjection_forget
#print axioms positiveProjection_fieldDegree
#print axioms positiveProjection_jointFieldAction


end
end IgusaAuxiliaryOrdinary
