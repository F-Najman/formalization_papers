import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Limits.MorphismProperty

/-!
# Geometric integrality of finite products over a field

The proper closed factors in the difference-map argument have finite
presentation over the field, so their actual finite product is
geometrically integral.
-/

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u
noncomputable section

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

private def geomIntegralFinitePresentation : ObjectProperty (Over B) :=
  fun X => GeometricallyIntegral X.hom ∧ LocallyOfFinitePresentation X.hom

private theorem geomIntegralFinitePresentation_of_iso {X Y : Over B} (s : X ≅ Y)
    (hX : geomIntegralFinitePresentation X) : geomIntegralFinitePresentation Y := by
  have hs : IsIso s.inv.left := inferInstanceAs (IsIso ((Over.forget B).map s.inv))
  have : MorphismProperty.RespectsIso @LocallyOfFinitePresentation :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have h := Over.w s.inv
  change GeometricallyIntegral Y.hom ∧ LocallyOfFinitePresentation Y.hom
  rw [← h]
  exact ⟨(MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral
    s.inv.left X.hom).mpr hX.1,
    (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
      s.inv.left X.hom).mpr hX.2⟩

private instance : (geomIntegralFinitePresentation (k := k)).IsClosedUnderIsomorphisms where
  of_iso s h := geomIntegralFinitePresentation_of_iso s h

set_option backward.isDefEq.respectTransparency false in
private theorem geomIntegralFinitePresentation_prod (X Y : Over B)
    (hX : geomIntegralFinitePresentation X) (hY : geomIntegralFinitePresentation Y) :
    geomIntegralFinitePresentation (X ⨯ Y) := by
  obtain ⟨hGX, hFX⟩ := hX
  obtain ⟨hGY, hFY⟩ := hY
  let f := pullback.fst X.hom Y.hom ≫ X.hom
  have hG : GeometricallyIntegral f := by
    rw [geometricallyIntegral_iff]
    intro L _ x Z fst snd h
    let e := ((h.isoIsPullback _ _ (.of_hasPullback _ _)) ≪≫
      (pullbackRightPullbackFstIso X.hom x (pullback.fst X.hom Y.hom)).symm).symm
    exact IsIntegral.of_isIso e.hom
  have hF : LocallyOfFinitePresentation f := inferInstanceAs
    (LocallyOfFinitePresentation (pullback.fst X.hom Y.hom ≫ X.hom))
  let e := Over.prodLeftIsoPullback X Y
  have he : e.hom ≫ f = (X ⨯ Y).hom :=
    (Over.prodLeftIsoPullback_hom_fst_assoc _ _ _).trans (Over.w prod.fst)
  change GeometricallyIntegral (X ⨯ Y).hom ∧ LocallyOfFinitePresentation (X ⨯ Y).hom
  rw [← he]
  exact ⟨(MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral e.hom f).mpr hG,
    (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation e.hom f).mpr hF⟩

private instance :
    (geomIntegralFinitePresentation (k := k)).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) where
  limitsOfShape_le X hX := by
    obtain ⟨t⟩ := (ObjectProperty.limitsOfShape_isEmpty_iff _ _ _).mp hX
    let Y := Over.mk (𝟙 B)
    have hY : geomIntegralFinitePresentation Y :=
      ⟨geometricallyIntegral_of_isIso (𝟙 B), inferInstanceAs (LocallyOfFinitePresentation (𝟙 B))⟩
    exact geomIntegralFinitePresentation_of_iso (t.uniqueUpToIso Over.mkIdTerminal).symm hY

private instance : (geomIntegralFinitePresentation (k := k)).IsClosedUnderBinaryProducts := by
  refine .mk' ?_
  rintro _ ⟨X, hX⟩
  exact (geomIntegralFinitePresentation (k := k)).prop_of_iso
    (HasLimit.isoOfNatIso (diagramIsoPair X)).symm
    (geomIntegralFinitePresentation_prod _ _ (hX ⟨WalkingPair.left⟩) (hX ⟨WalkingPair.right⟩))

private instance : (geomIntegralFinitePresentation (k := k)).IsClosedUnderFiniteProducts := .mk'

/-- A finite product of geometrically integral schemes of finite presentation
over a field is geometrically integral. -/
theorem geometricallyIntegral_finite_product_of_field {I : Type*} [Finite I] (X : I → Over B)
    (hX : ∀ i, GeometricallyIntegral (X i).hom)
    (hFX : ∀ i, LocallyOfFinitePresentation (X i).hom) :
    GeometricallyIntegral (∏ᶜ X).hom :=
  ((geomIntegralFinitePresentation (k := k)).prop_product
    (fun i => ⟨hX i, hFX i⟩)).1

end
end GonalityDensity

#print axioms GonalityDensity.geometricallyIntegral_finite_product_of_field
