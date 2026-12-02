import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Finite pencils on regular proper curves over arbitrary fields -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

/-- The two-chart model associated to a transcendental rational function gives
a finite morphism to the projective line, over its field of definition. -/
theorem exists_finite_to_projectiveLine_of_isCurveOver
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [X.IsCurveOver k] [∀ y : CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X))] :
    ∃ g : X ⟶ projectiveLine k, IsFinite g ∧ g.IsOver (Spec (.of k)) := by
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := hF.finiteDimensional_adjoin hx
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  let g : X ⟶ projectiveLine k :=
    (X.isoTwoChartModel (hX ▸ hx.ne_zero) (hX ▸ hx)).hom ≫
      twoChartModel.toProjectiveLine hF (hX ▸ hx.ne_zero)
  exact ⟨g, inferInstance, inferInstance⟩

/-- The closed fibre of a smooth proper geometrically integral relative curve
has a finite pencil over the residue field of a local base ring. -/
theorem exists_finite_to_projectiveLine_localClosedFibre
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (q : X ⟶ Spec (.of R))
    [IsProper q] [SmoothOfRelativeDimension 1 q] [GeometricallyIntegral q] :
    let k := IsLocalRing.ResidueField R
    let s := CommRingCat.localClosedPoint (.of R)
    let C := pullback q s
    letI : C.Over (Spec (.of k)) := ⟨pullback.snd q s⟩
    ∃ g : C ⟶ projectiveLine k, IsFinite g ∧ g.IsOver (Spec (.of k)) := by
  dsimp only
  let k := IsLocalRing.ResidueField R
  let s := CommRingCat.localClosedPoint (.of R)
  let C := pullback q s
  let : C.Over (Spec (.of k)) := ⟨pullback.snd q s⟩
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral (f := q) s
    (pullback.fst q s) (pullback.snd q s) (.of_hasPullback q s)
  have : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper (pullback.snd q s))
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd q s))
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth k (X := C)
  exact exists_finite_to_projectiveLine_of_isCurveOver k C

#print axioms exists_finite_to_projectiveLine_localClosedFibre

#print axioms exists_finite_to_projectiveLine_of_isCurveOver

end GonalityDensity
