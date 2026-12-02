import DensityPicardAbelProperImage
import DensityPicardHenselianExistence
import DensityPicardSeparated
import DensityPicardDegreeZeroBaseChange
import TauCeti.AlgebraicGeometry.AbelianScheme.Basic

/-!
# The actual relative degree-zero Picard abelian scheme

The smooth degree-zero representative over the Henselian base is
separated. The proper genus-degree divisor scheme supplies universal
closedness and geometric connectedness. These properties give an abelian
scheme with its canonical Picard group law.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme IsLocalRing

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [IsAlgClosed (ResidueField R)] {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The degree-zero relative Picard scheme is proper and geometrically
connected over the Henselian base with algebraically closed residue field. -/
theorem isProper_and_geometricallyConnected_picardComponent_zero_of_henselian_algClosedResidue
    [HasPicardComponent f 0] :
    IsProper (picardComponent f 0).hom ∧ GeometricallyConnected (picardComponent f 0).hom := by
  have : Smooth (picardComponent f 0).hom := smooth_picardComponent_zero_of_henselian_algClosedResidue π
  have : IsSeparated (picardComponent f 0).hom := isSeparated_picardComponent_zero_of_finite_to_projectiveLine π
  let d := residueFibreGenus f (IsLocalRing.closedPoint R)
  have : ConnectedSpace ↥S := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  have hd (x : S) : residueFibreGenus f x ≤ d := (residueFibreGenus_eq_of_preconnected π x _).le
  obtain ⟨a, ha⟩ := exists_section_of_henselian_algClosedResidue (R := R) (C := C)
  obtain ⟨θ⟩ := nonempty_relativePicardDegreeOfSection f a ha (d : ℤ)
  obtain ⟨hUC, hGC⟩ := universallyClosed_and_geometricallyConnected_picardComponent_zero π d hd θ
  exact ⟨⟨⟩, hGC⟩

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical relative degree-zero Picard abelian scheme. -/
def picardComponentZeroAbelianScheme_of_henselian_algClosedResidue : AbelianScheme S := by
  let : HasPicardComponent f 0 := hasPicardComponent_zero_of_henselian_algClosedResidue π
  let P := picardComponent f 0
  have h := isProper_and_geometricallyConnected_picardComponent_zero_of_henselian_algClosedResidue π
  exact
    { toOver := P
      grpObj := inferInstance
      isProper := h.1
      smooth := smooth_picardComponent_zero_of_henselian_algClosedResidue π
      geometricallyConnected := h.2 }

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The underlying scheme of the abelian model represents the canonical
degree-zero relative Picard functor. -/
def picardComponentZeroAbelianScheme_representableBy :
    (relativePicardDegreeFppfSubfunctor f 0).toFunctor.RepresentableBy
      (picardComponentZeroAbelianScheme_of_henselian_algClosedResidue π).toOver := by
  let : HasPicardComponent f 0 := hasPicardComponent_zero_of_henselian_algClosedResidue π
  exact picardComponentRepresentableBy f 0

#print axioms isProper_and_geometricallyConnected_picardComponent_zero_of_henselian_algClosedResidue
#print axioms picardComponentZeroAbelianScheme_of_henselian_algClosedResidue
#print axioms picardComponentZeroAbelianScheme_representableBy

end
end GonalityDensity
