import IgusaArithmeticWild
import IgusaGenericOrientationFibre
import IgusaAuxiliaryOrdinaryCoarseSections
import IgusaChartActionResidual

/-! # Arithmetic conjugation of the primitive Igusa marking -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry
open IgusaTameCuspInertia IgusaGenericOrientation IgusaAuxiliaryOrdinary
open IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction
open scoped WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k F L : Type} [Field k] [Field F] [Field L] [IsSepClosed L] [Algebra F L]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable (b : Spec (.of F) ⟶ Spec (.of k)) {p : ℕ} [Fact p.Prime] [CharP k p] (n : ℕ)

local notation "hS" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of k)
local notation "X" => extensionModel (L := L) E b
local notation "Y" => fieldModel E b
local notation "hX" => ellipticChar p hS X
local notation "hY" => ellipticChar p hS Y
local notation "π" => modelProjection (L := L) (W := E) b

private abbrev GeneratorPoint :=
  Over.mk (extBase : Spec (.of L) ⟶ Spec (.of F)) ⟶
    Over.mk (generatorStructureMap (Y).curve p hY n)

variable (z : GeneratorPoint (L := L) E b n)

private def primitivePointOfGenerator :
    {x : (X).base ⟶ primitiveScheme p hS Y n //
      x ≫ structureMap (Y).curve p hY n = (π).base} :=
  ⟨z.left ≫ fromGeneratorOpen (Y).curve p hY n, by
    rw [Category.assoc, fromGeneratorOpen_structureMap]
    exact Over.w z⟩

/-- The arithmetic generator over the separable extension gives a section of
the primitive divisor on the base-changed elliptic curve. -/
def arithmeticPrimitiveSection : PrimitiveSection p hS n X :=
  (primitiveSectionEquivFibre p hS n π).symm (primitivePointOfGenerator E b n z)

private abbrev wildScalar (hOrdF : IsGeometricallyOrdinary E.toEllipticCurveGeom p)
    (σ : L ≃ₐ[F] L) :=
  ordinaryVerschiebungAction E.toEllipticCurveGeom p hY (n + 1) hOrdF σ

theorem arithmeticGenerator_conjugate
    (hOrdF : IsGeometricallyOrdinary E.toEllipticCurveGeom p) (σ : L ≃ₐ[F] L) :
    autBase σ.toAlgHom ≫ z.left = z.left ≫ (generatorUnit (Y).curve p hY n (wildScalar E b n hOrdF σ)).left := by
  let I := generatorIncl (Y).curve p hY n
  let u := wildScalar E b n hOrdF σ
  have H := congrArg (fun x : VerschiebungPoints (L := L) (Y).curve p hY (n + 1) ↦ x.left)
    (ordinaryVerschiebungAction_apply (Y).curve p hY (n + 1) hOrdF σ (z ≫ I))
  rw [verschiebungGaloisAction_left, Over.comp_left, Over.comp_left] at H
  apply (cancel_mono (generatorOpen (Y).curve p hY n).ι).mp
  change (autBase σ.toAlgHom ≫ z.left) ≫ I.left =
    (z.left ≫ (generatorUnit (Y).curve p hY n u).left) ≫ I.left
  have hc := congrArg (fun f ↦ Over.Hom.left f)
    (generatorUnit_comp (Y).curve p hY n u)
  rw [Over.comp_left, Over.comp_left] at hc
  rw [Category.assoc, Category.assoc, hc, ← Category.assoc]
  exact H

/-- Pulling the actual arithmetic generator back by a Galois-family arrow
scales the primitive marking by the actual finite Verschiebung character. -/
theorem arithmeticPrimitiveSection_conjugate
    (hOrdF : IsGeometricallyOrdinary E.toEllipticCurveGeom p)
    (hOrdL : IsGeometricallyOrdinary (E⁄L).toEllipticCurveGeom p) (σ : L ≃ₐ[F] L) :
    let _ : IsIso (fromGeneratorOpen (X).curve p hX n) :=
      isIso_fromGeneratorOpen (X).curve p hX hOrdL n
    (pullbackPrimitiveSection p hS n (extensionAut E b σ.toAlgHom)
      (arithmeticPrimitiveSection E b n z)).val =
    (arithmeticPrimitiveSection E b n z).val ≫
      (residualUnit (X).curve p hX n (wildScalar E b n hOrdF σ)).left := by
  dsimp only
  let : IsIso (fromGeneratorOpen (X).curve p hX n) :=
    isIso_fromGeneratorOpen (X).curve p hX hOrdL n
  let : IsIso (fromGeneratorOpen (Y).curve p hY n) :=
    isIso_fromGeneratorOpen (Y).curve p hY hOrdF n
  let u := wildScalar E b n hOrdF σ
  let t := extensionAut E b σ.toAlgHom
  let s := arithmeticPrimitiveSection E b n z
  let g := familyPrimitiveMap p hS n π
  let sx := (residualUnit (X).curve p hX n u).left
  let sy := (residualUnit (Y).curve p hY n u).left
  have hp : s.val ≫ g = z.left ≫ fromGeneratorOpen (Y).curve p hY n := by
    exact congrArg Subtype.val
      ((primitiveSectionEquivFibre p hS n π).apply_symm_apply (primitivePointOfGenerator E b n z))
  have hg : familyPrimitiveMap p hS n t ≫ g = g := by
    rw [← familyPrimitiveMap_comp, extensionAut_comp_modelProjection]
  have hs : g ≫ sy = sx ≫ g :=
    primitiveProjection_unit ⟨(π).total, (π).isPullback, (π).zero_total⟩ p hY n u
  have hunit : fromGeneratorOpen (Y).curve p hY n ≫ sy =
      (generatorUnit (Y).curve p hY n u).left ≫ fromGeneratorOpen (Y).curve p hY n := by
    exact congrArg (fun f ↦ Over.Hom.left f)
      (generatorToResidual_residualUnit (Y).curve p hY n u)
  change (pullbackPrimitiveSection p hS n t s).val = s.val ≫ sx
  apply (familyPrimitiveMap_isPullback p hS n π).hom_ext
  · change (pullbackPrimitiveSection p hS n t s).val ≫ g = (s.val ≫ sx) ≫ g
    calc
      _ = ((pullbackPrimitiveSection p hS n t s).val ≫ familyPrimitiveMap p hS n t) ≫ g := by
        rw [Category.assoc, hg]
      _ = (autBase σ.toAlgHom ≫ s.val) ≫ g := by
        rw [pullbackPrimitiveSection_fac]
        rfl
      _ = autBase σ.toAlgHom ≫ z.left ≫ fromGeneratorOpen (Y).curve p hY n := by
        rw [Category.assoc, hp]
      _ = (z.left ≫ fromGeneratorOpen (Y).curve p hY n) ≫ sy := by
        rw [← Category.assoc, arithmeticGenerator_conjugate E b n z hOrdF σ,
          Category.assoc, Category.assoc, hunit]
      _ = (s.val ≫ sx) ≫ g := by rw [← hp, Category.assoc, hs, ← Category.assoc]
  · change (pullbackPrimitiveSection p hS n t s).val ≫ structureMap (X).curve p hX n =
      (s.val ≫ sx) ≫ structureMap (X).curve p hX n
    rw [(pullbackPrimitiveSection p hS n t s).property, Category.assoc]
    have hw : sx ≫ structureMap (X).curve p hX n = structureMap (X).curve p hX n :=
      Over.w (residualUnit (X).curve p hX n u)
    rw [hw, s.property]

#print axioms arithmeticPrimitiveSection_conjugate

end
end IgusaArithmetic
