import DensityHilbertProjective
import DensityPointedDivisorRepresentative

/-!
# Proper degree-divisor schemes of projective curves
-/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

section Projective

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [X.IsProjectiveOver R]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
    (d : ℕ)

/-- The degree-divisor scheme of a smooth geometrically integral projective curve over an
affine base. -/
noncomputable def projectiveDegreeDivisorScheme : Over (Spec (.of R)) :=
  letI := isRepresentable_relativeEffectiveCartierDegree_of_isProjectiveOver (R := R) (X := X) d
  (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of R)) d).toFunctor.reprX

/-- The degree-divisor scheme represents the actual relative effective Cartier degree functor. -/
noncomputable def projectiveDegreeDivisorSchemeRepresentableBy :
    (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of R)) d).toFunctor.RepresentableBy
      (projectiveDegreeDivisorScheme R X d) :=
  letI := isRepresentable_relativeEffectiveCartierDegree_of_isProjectiveOver (R := R) (X := X) d
  (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of R)) d).toFunctor.representableBy

/-- The relative degree-divisor scheme is proper over a locally noetherian affine base. -/
instance isProper_projectiveDegreeDivisorScheme [IsLocallyNoetherian (Spec (.of R))] :
    IsProper (projectiveDegreeDivisorScheme R X d).hom :=
  isProper_singleDegreeDivisorRepresentative (X ↘ Spec (.of R)) d
    (projectiveDegreeDivisorSchemeRepresentableBy R X d)

#print axioms projectiveDegreeDivisorSchemeRepresentableBy
#print axioms isProper_projectiveDegreeDivisorScheme

end Projective

section Finite

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    [Y.IsProjectiveOver R] (π : X ⟶ Y) [IsFinite π]
    [SmoothOfRelativeDimension 1 (π ≫ (Y ↘ Spec (.of R)))]
    [GeometricallyIntegral (π ≫ (Y ↘ Spec (.of R)))] (d : ℕ)

/-- The degree-divisor scheme of a smooth geometrically integral curve finite over a
projective scheme over an affine base. -/
noncomputable def finiteToProjectiveDegreeDivisorScheme : Over (Spec (.of R)) :=
  letI := isRepresentable_relativeEffectiveCartierDegree_of_finite_to_projective (R := R) π d
  (relativeEffectiveCartierDegreeSubfunctor (π ≫ (Y ↘ Spec (.of R))) d).toFunctor.reprX

/-- The finite-to-projective construction represents the actual degree-divisor functor. -/
noncomputable def finiteToProjectiveDegreeDivisorSchemeRepresentableBy :
    (relativeEffectiveCartierDegreeSubfunctor (π ≫ (Y ↘ Spec (.of R))) d).toFunctor.RepresentableBy
      (finiteToProjectiveDegreeDivisorScheme R π d) :=
  letI := isRepresentable_relativeEffectiveCartierDegree_of_finite_to_projective (R := R) π d
  (relativeEffectiveCartierDegreeSubfunctor (π ≫ (Y ↘ Spec (.of R))) d).toFunctor.representableBy

/-- The finite-to-projective degree-divisor scheme is proper over the locally noetherian base. -/
instance isProper_finiteToProjectiveDegreeDivisorScheme [IsLocallyNoetherian (Spec (.of R))] :
    IsProper (finiteToProjectiveDegreeDivisorScheme R π d).hom :=
  isProper_singleDegreeDivisorRepresentative (π ≫ (Y ↘ Spec (.of R))) d
    (finiteToProjectiveDegreeDivisorSchemeRepresentableBy R π d)

#print axioms finiteToProjectiveDegreeDivisorSchemeRepresentableBy
#print axioms isProper_finiteToProjectiveDegreeDivisorScheme

end Finite

end GonalityDensity
