import DensityPicardHenselianDescent

/-!
# Actual degree-zero Picard over perfect fields

A perfect field is Henselian and canonically isomorphic to its residue
field. The relative Picard representability theorem therefore gives the
actual Jacobian over the original coefficient field.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  (π : X ⟶ projectiveLine k) [IsFinite π] [π.IsOver (Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => X ↘ Spec (CommRingCat.of k)
local notation "F" => Subfunctor.toFunctor (relativePicardDegreeFppfSubfunctor f 0)

include π in
/-- The degree-zero Picard functor of a smooth proper geometrically integral
curve finite over a projective line is represented by an abelian scheme
over its original perfect coefficient field. -/
theorem exists_picardComponentZeroAbelianScheme_over_perfectField :
    ∃ A : AbelianScheme S, Nonempty ((F).RepresentableBy A.toOver) := by
  let eκ := RingEquiv.ofBijective (algebraMap k (ResidueField k))
    ⟨(algebraMap k (ResidueField k)).injective, IsLocalRing.residue_surjective⟩
  have : PerfectField (ResidueField k) := PerfectField.of_ringEquiv eκ
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]
    infer_instance
  exact exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue π

#print axioms exists_picardComponentZeroAbelianScheme_over_perfectField

end
end GonalityDensity
