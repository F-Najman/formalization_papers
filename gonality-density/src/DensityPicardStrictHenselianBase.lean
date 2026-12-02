import DensityPicardWittAbelianScheme
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.Noetherian
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# The Jacobian over the strict Henselization

Over a Noetherian local base with perfect residue field, the strict
Henselization with respect to an algebraic closure gives the geometric
Henselian model used by the relative Picard construction.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {R Ω : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
  [Algebra.IsSeparable (ResidueField R) Ω]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "B" => (StrictHenselization.algebra R Ω)
local notation "S" => Spec (CommRingCat.of (StrictHenselization.algebra R Ω))
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "g" => Spec.algebraMap R (StrictHenselization.algebra R Ω)
local notation "q" => pullback.fst g f

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The strict Henselization of a smooth proper geometrically integral
curve's base with algebraically closed geometric residue field has the
full relative Picard scheme and its degree-zero abelian scheme. -/
theorem exists_picardScheme_and_picardComponentZeroAbelianScheme_over_strictHenselization
    [IsProper q] [SmoothOfRelativeDimension 1 q] [GeometricallyIntegral q] :
    HasPicardScheme q ∧
      ∃ A : AbelianScheme S,
        Nonempty ((relativePicardDegreeFppfSubfunctor q 0).toFunctor.RepresentableBy A.toOver) := by
  have : IsLocalHom (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R (ResidueField R) Ω]
    infer_instance
  have : IsNoetherianRing B := StrictHenselization.isNoetherianRing R Ω
  have : IsAlgClosed (ResidueField B) :=
    IsAlgClosed.of_ringEquiv _ _ (StrictHenselization.residueFieldEquiv R Ω).toRingEquiv.symm
  let Y := pullback g f
  let : Y.Over S := ⟨q⟩
  have h : IsPullback (pullback.snd g f) (Y ↘ S) f g := (IsPullback.of_hasPullback g f).flip
  have : IsProper (Y ↘ S) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (Y ↘ S) := inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : GeometricallyIntegral (Y ↘ S) := inferInstanceAs (GeometricallyIntegral q)
  obtain ⟨j, hj, hjo⟩ := exists_finite_to_projectiveLine_of_affine_baseChange h π
  exact ⟨hasPicardScheme_of_henselian_algClosedResidue j,
    ⟨picardComponentZeroAbelianScheme_of_henselian_algClosedResidue j,
      ⟨picardComponentZeroAbelianScheme_representableBy j⟩⟩⟩

#print axioms exists_picardScheme_and_picardComponentZeroAbelianScheme_over_strictHenselization

end
end GonalityDensity
