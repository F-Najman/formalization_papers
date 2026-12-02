import Theorem11GoodReduction
import DensityProjectiveDivisorRepresentative

/-! # Proper divisor schemes for every good-reduction curve over a DVR -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

variable {C : Scheme.{u}} (f : C ⟶ Spec (.of R))
  [hfp : IsProper f] [hfs : SmoothOfRelativeDimension 1 f] [hfi : GeometricallyIntegral f]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_divisor_representative_of_finite_pencil
    (j : C ⟶ projectiveLine R) [IsFinite j] (d : ℕ)
    (p : C ⟶ Spec (.of R)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    [GeometricallyIntegral p] (he : j ≫ (projectiveLine R ↘ Spec (.of R)) = p) :
    ∃ H : Over (Spec (.of R)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H) := by
  subst p
  exact ⟨finiteToProjectiveDegreeDivisorScheme R j d, inferInstance,
    ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy R j d⟩⟩

include hfp hfs hfi in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-`d` effective-divisor functor of a good-reduction curve over a DVR
has a proper representative over the DVR. -/
theorem exists_divisor_representative_goodModel (d : ℕ) :
    ∃ H : Over (Spec (.of R)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) := by
  let modelOver : C.Over (Spec (.of R)) := ⟨f⟩
  have hp : IsProper (C ↘ Spec (.of R)) := hfp
  have hs : SmoothOfRelativeDimension 1 (C ↘ Spec (.of R)) := hfs
  have hi : GeometricallyIntegral (C ↘ Spec (.of R)) := hfi
  obtain ⟨j, hj, hj'⟩ := Theorem11.exists_finite_pencil_goodModel (R := R) (X := C)
  exact exists_divisor_representative_of_finite_pencil j d f hj'.comp_over

#print axioms exists_divisor_representative_goodModel

end
end Lemma42
