import DensityPicardWittBase
import DensityPicardAbelianScheme
import DensityPicardAllDegrees

/-!
# The actual Picard abelian scheme over the geometric Witt DVR

A smooth proper geometrically integral curve finite over the projective
line has its canonical degree-zero Picard abelian scheme over
`W(𝔽̄_p)`. The same construction applies after base change of a model
from any coefficient ring mapping to this DVR.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

section WittCurve

variable (p : ℕ) [Fact p.Prime]

variable {C : Scheme.{0}} [C.Over (Spec (.of (geometricWittDVR p)))]
  [IsProper (C ↘ Spec (.of (geometricWittDVR p)))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of (geometricWittDVR p)))]
  [GeometricallyIntegral (C ↘ Spec (.of (geometricWittDVR p)))]
  (π : C ⟶ projectiveLine (geometricWittDVR p)) [IsFinite π]
  [π.IsOver (Spec (.of (geometricWittDVR p)))]

local notation "S" => Spec (CommRingCat.of (geometricWittDVR p))
local notation "f" => C ↘ S

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The actual relative Jacobian over the unramified geometric Witt DVR. -/
def picardComponentZeroAbelianScheme_of_wittVector : AbelianScheme S := by
  have : HenselianLocalRing (geometricWittDVR p) := henselianLocalRing_wittVector p _
  have : IsAlgClosed (ResidueField (geometricWittDVR p)) :=
    IsAlgClosed.of_ringEquiv _ _ (wittVectorResidueFieldRingEquiv p _).symm
  exact picardComponentZeroAbelianScheme_of_henselian_algClosedResidue π

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The actual relative Jacobian represents the degree-zero Picard sheaf. -/
def picardComponentZeroAbelianScheme_of_wittVector_representableBy :
    (relativePicardDegreeFppfSubfunctor f 0).toFunctor.RepresentableBy
      (picardComponentZeroAbelianScheme_of_wittVector p π).toOver := by
  have : HenselianLocalRing (geometricWittDVR p) := henselianLocalRing_wittVector p _
  have : IsAlgClosed (ResidueField (geometricWittDVR p)) :=
    IsAlgClosed.of_ringEquiv _ _ (wittVectorResidueFieldRingEquiv p _).symm
  exact picardComponentZeroAbelianScheme_representableBy π

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The full relative Picard scheme also exists over the Witt DVR. -/
theorem hasPicardScheme_of_wittVector : HasPicardScheme f := by
  have : HenselianLocalRing (geometricWittDVR p) := henselianLocalRing_wittVector p _
  have : IsAlgClosed (ResidueField (geometricWittDVR p)) :=
    IsAlgClosed.of_ringEquiv _ _ (wittVectorResidueFieldRingEquiv p _).symm
  exact hasPicardScheme_of_henselian_algClosedResidue π

end WittCurve

section CurveBaseChange

variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [Algebra R (geometricWittDVR p)]
  {C : Scheme.{0}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ S
local notation "W" => geometricWittDVR p
local notation "s" => Spec.algebraMap R W

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Base-changing the curve model and its finite map to the projective
line gives an actual smooth proper degree-zero Picard abelian scheme
over the geometric Witt DVR. -/
theorem exists_picardComponentZeroAbelianScheme_after_wittBaseChange :
    ∃ A : AbelianScheme (Spec (.of W)),
      Nonempty ((relativePicardDegreeFppfSubfunctor (pullback.fst s f) 0).toFunctor.RepresentableBy
        A.toOver) := by
  let Y := pullback s f
  let : Y.Over (Spec (.of W)) := ⟨pullback.fst s f⟩
  let q := Y ↘ Spec (.of W)
  have hq : IsPullback (pullback.snd s f) q f s := (IsPullback.of_hasPullback s f).flip
  have : IsProper q := MorphismProperty.of_isPullback hq inferInstance
  have : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback hq inferInstance
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback hq inferInstance
  obtain ⟨j, hj, hjo⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hq π
  exact ⟨picardComponentZeroAbelianScheme_of_wittVector p j,
    ⟨picardComponentZeroAbelianScheme_of_wittVector_representableBy p j⟩⟩

end CurveBaseChange

#print axioms picardComponentZeroAbelianScheme_of_wittVector
#print axioms picardComponentZeroAbelianScheme_of_wittVector_representableBy
#print axioms hasPicardScheme_of_wittVector
#print axioms exists_picardComponentZeroAbelianScheme_after_wittBaseChange

end
end GonalityDensity
