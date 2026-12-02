import DensityCubeProductBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Geometric integrality of the actual product over a field -/

open AlgebraicGeometry CategoryTheory Limits

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false

/-- The actual fibre product of two proper geometrically integral varieties over a field is
geometrically integral. Its field base changes have a flat, universally open projection with
geometrically integral fibres to a locally Noetherian integral scheme. -/
theorem geometricallyIntegral_cubeProduct
    {k : Type u} [Field k] {X Y Q : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} {pX : Q ⟶ X} {pY : Q ⟶ Y}
    [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g]
    (H : IsPullback pX pY f g) : GeometricallyIntegral (pX ≫ f) := by
  constructor
  intro K _ a T s t HT
  let q := pX ≫ f
  let YA := pullback g a
  let XA := pullback f a
  let QA := pullback q a
  let p := cubeBaseChangeMap a pX (rfl : pX ≫ f = pX ≫ f)
  have HA := isPullback_cubeBaseChangedProduct a H
  have hX : GeometricallyIntegral (pullback.snd f a) := inferInstance
  have hY : GeometricallyIntegral (pullback.snd g a) := inferInstance
  have hGX : IsIntegral XA := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd f a)
  have hNX : IsLocallyNoetherian XA := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f a)
  have hP : GeometricallyIntegral p := MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    HA.flip hY
  have hy : Flat (pullback.snd g a) := inferInstance
  have hF : Flat p := MorphismProperty.of_isPullback (P := @Flat) HA.flip hy
  have hYfp : LocallyOfFinitePresentation (pullback.snd g a) := inferInstance
  have hFp : LocallyOfFinitePresentation p := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) HA.flip hYfp
  have hO : UniversallyOpen p := inferInstance
  have hQ : IsIntegral QA := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  exact IsIntegral.of_isIso HT.isoPullback.inv

#print axioms geometricallyIntegral_cubeProduct

end GonalityDensity
