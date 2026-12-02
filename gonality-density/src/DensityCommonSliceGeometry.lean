import DensityWeightedGeometricScaling
import DensityTranslationIntersection
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Product surfaces from a geometric curve section

A smooth geometrically connected curve section and its Frobenius conjugate
give smooth integral surfaces with the expected dimension.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

variable {K : Type u} [Field K] {C B : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) (b : B ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
  [SmoothOfRelativeDimension 1 b] [GeometricallyConnected b]

/-- A product of smooth geometrically connected curves is smooth of relative dimension
two, geometrically connected, and geometrically integral. -/
theorem product_geometric_curves_geometry :
    let f := pullback.fst c b ≫ c
    SmoothOfRelativeDimension 2 f ∧ GeometricallyConnected f ∧ GeometricallyIntegral f ∧
      IsIntegral (pullback c b : Scheme.{u}) ∧ topologicalKrullDim (pullback c b : Scheme.{u}) = 2 := by
  let f := pullback.fst c b ≫ c
  have hd : SmoothOfRelativeDimension (1 + 1) (pullback.fst c b ≫ c) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp 1 1 (pullback.fst c b) c
  have hconn : GeometricallyConnected f := GeometricallyConnected.comp _ _
  have hSmooth : SmoothOfRelativeDimension 2 f := hd
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have hi : GeometricallyIntegral f := inferInstance
  have hX : IsIntegral (pullback c b : Scheme.{u}) :=
    GeometricallyIntegral.isIntegral_of_subsingleton f
  exact ⟨hSmooth, hconn, hi, hX, topologicalKrullDim_eq_of_smoothOfRelativeDimension f⟩

/-- The same surface properties hold when the second curve is replaced by a base change
along any field endomorphism, including the Frobenius twist used for geometric slicing. -/
theorem product_geometric_curves_twist_geometry (σ : Spec (.of K) ⟶ Spec (.of K)) :
    let f := pullback.fst c (pullback.snd b σ) ≫ c
    SmoothOfRelativeDimension 2 f ∧ GeometricallyConnected f ∧ GeometricallyIntegral f ∧
      IsIntegral (pullback c (pullback.snd b σ) : Scheme.{u}) ∧
        topologicalKrullDim (pullback c (pullback.snd b σ) : Scheme.{u}) = 2 :=
  product_geometric_curves_geometry c (pullback.snd b σ)

end

end GonalityDensity

#print axioms GonalityDensity.product_geometric_curves_geometry
#print axioms GonalityDensity.product_geometric_curves_twist_geometry
