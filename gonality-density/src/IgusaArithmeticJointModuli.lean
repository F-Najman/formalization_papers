import IgusaArithmeticTameModuli
import IgusaArithmeticWildModuli
import IgusaAuxiliaryOrdinaryCoarsePoints

/-! # The joint arithmetic orbit of an actual fine Igusa point -/

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IgusaPrincipalMass IgusaMarkedTower
open IgusaFullLevelUniversal IgusaTameCuspInertia IgusaGenericOrientation IgusaTameAction
open IgusaAuxiliaryOrdinary IgusaAuxiliaryCurve IgusaAuxiliaryModuli
open IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction IgusaGonality
open scoped MatrixGroups WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option maxSynthPendingDepth 4
set_option maxRecDepth 3500

attribute [local instance] Classical.decEq

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
variable {p N : ℕ} [Fact p.Prime] [CharP k p] [NeZero N]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable (b : Spec (.of F) ⟶ Spec (.of k)) (T : Mark k p N) (n : ℕ)

local notation "hS" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of k)
local notation "X" => extensionModel (L := L) E b
local notation "Y" => fieldModel E b
local notation "hX" => ellipticChar p hS X
local notation "hY" => ellipticChar p hS Y
local notation "hT" => ellipticChar p hS (markedFamily T)
local notation "hstable" => Theorem12.tameComponent_stable T

private abbrev GeneratorPoint :=
  Over.mk (extBase : Spec (.of L) ⟶ Spec (.of F)) ⟶
    Over.mk (generatorStructureMap (Y).curve p hY n)

/-- The positive-level classifying point of the actual arithmetic generator
and the arithmetic tame marking represented by the cartesian family arrow. -/
def arithmeticPositivePoint (zz : GeneratorPoint (L := L) E b n)
    (ff : X ⟶ markedFamily T) : Spec (.of L) ⟶ T.positive n :=
  (primitiveSectionEquivFibre p hS n ff (arithmeticPrimitiveSection E b n zz)).val

omit [IsAlgClosed k] [IsSepClosed L] [Algebra k F] [Algebra k L] [IsScalarTower k F L] in
theorem arithmeticPositivePoint_projection (z : GeneratorPoint (L := L) E b n)
    (f : X ⟶ markedFamily T) :
    arithmeticPositivePoint E b T n z f ≫ T.projection n = f.base :=
  (primitiveSectionEquivFibre p hS n f (arithmeticPrimitiveSection E b n z)).property

/-- At every positive fine level, field conjugacy of the actual arithmetic
point is the joint level action. The deck element uses inverse tame basis
change and the direct wild scalar. -/
theorem arithmeticPositivePoint_galoisOrbit
    (z : GeneratorPoint (L := L) E b n) (f : X ⟶ markedFamily T)
    (α : affineMarkingType (L := L) (N := N) E b)
    (hf : (ModuliProblem.gamma (Spec (.of k)) N).map f.op (componentUniversalMark T) = α)
    (hL : (N : L) ≠ 0)
    (hOrdF : IsGeometricallyOrdinary E.toEllipticCurveGeom p)
    (hOrdL : IsGeometricallyOrdinary (E⁄L).toEllipticCurveGeom p)
    (σ : L ≃ₐ[F] L) :
    let B := fullLevelEquivBasis (E⁄L) N hL (coordinateMark E b α)
    let r := geometricTameAction (k := k) E N B hL σ
    let u := ordinaryVerschiebungAction E.toEllipticCurveGeom p hY (n + 1) hOrdF σ
    let g : LevelGroup p (n + 1) N := (u, r⁻¹)
    autBase σ.toAlgHom ≫ arithmeticPositivePoint E b T n z f =
      arithmeticPositivePoint E b T n z f ≫
        (chartAction T (n + 1) g).asIso.hom := by
  dsimp only
  let B := fullLevelEquivBasis (E⁄L) N hL (coordinateMark E b α)
  let r := geometricTameAction (k := k) E N B hL σ
  let u := ordinaryVerschiebungAction E.toEllipticCurveGeom p hY (n + 1) hOrdF σ
  let g : LevelGroup p (n + 1) N := (u, r⁻¹)
  let a := arithmeticPositivePoint E b T n z f
  let t := extensionAut E b σ.toAlgHom
  let c := componentFamilyMap T.tame T.fine T.point hstable r
  let s := arithmeticPrimitiveSection E b n z
  let : IsIso (fromGeneratorOpen (X).curve p hX n) :=
    isIso_fromGeneratorOpen (X).curve p hX hOrdL n
  let : IsSchemeTheoreticallyDominant (fromGeneratorOpen (markedFamily T).curve p hT n) :=
    @IgusaIntegralCover.generator_dense T.base (markedFamily T).curve p _ hT n
      (T.positive_integral n)
      (componentPrimitive_generatorNonempty k N T.tame T.fine p
        T.model.equation T.model.supersingular T.marking n)
  let vx := (residualUnit (X).curve p hX n u).left
  let vy := (residualUnit (markedFamily T).curve p hT n u).left
  have hc : f ≫ c = t ≫ f := tameFineFamily_galoisOrbit E b hL T α f hf σ
  have hp : (pullbackPrimitiveSection p hS n t s).val = s.val ≫ vx :=
    arithmeticPrimitiveSection_conjugate E b n z hOrdF hOrdL σ
  have hσ : autBase σ.toAlgHom ≫ s.val =
      (s.val ≫ vx) ≫ familyPrimitiveMap p hS n t := by
    have hh := pullbackPrimitiveSection_fac p hS n t s
    rw [hp] at hh
    exact hh.symm
  have hu : familyPrimitiveMap p hS n f ≫ vy = vx ≫ familyPrimitiveMap p hS n f :=
    primitiveProjection_unit ⟨f.total, f.isPullback, f.zero_total⟩ p hT n u
  have hdeck : (chartAction T (n + 1) g).asIso.hom = vy ≫ familyPrimitiveMap p hS n c := by
    change T.jointMap hstable n g⁻¹ = _
    change (residualUnit (markedFamily T).curve p hT n (g⁻¹).1⁻¹).left ≫
      familyPrimitiveMap p hS n
        (componentFamilyMap T.tame T.fine T.point hstable (g⁻¹).2) = _
    change (residualUnit (markedFamily T).curve p hT n (u⁻¹)⁻¹).left ≫
      familyPrimitiveMap p hS n
        (componentFamilyMap T.tame T.fine T.point hstable (r⁻¹)⁻¹) = _
    simp only [inv_inv, vy, c]
  change autBase σ.toAlgHom ≫ a = a ≫ (chartAction T (n + 1) g).asIso.hom
  rw [hdeck]
  change autBase σ.toAlgHom ≫ s.val ≫ familyPrimitiveMap p hS n f =
    (s.val ≫ familyPrimitiveMap p hS n f) ≫ vy ≫ familyPrimitiveMap p hS n c
  rw [← Category.assoc, hσ, Category.assoc, ← familyPrimitiveMap_comp, ← hc,
    familyPrimitiveMap_comp, ← Category.assoc, Category.assoc s.val, ← hu, Category.assoc,
    Category.assoc]
  simp only [Category.assoc]

#print axioms arithmeticPositivePoint
#print axioms arithmeticPositivePoint_galoisOrbit

end
end IgusaArithmetic
