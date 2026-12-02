import DensityMordellLangQuotientRound4QuotientBaseChange
import DensityPicardFieldAffineNeighbourhood
import DensityPicardStableAffineDescent
import DensityPicardFiniteDescentCore

/-!
# Effective arithmetic descent from a finite-field quotient model
-/

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [Module.Finite k L]

local notation "B" => Spec (CommRingCat.of k)
local notation "B'" => Spec (CommRingCat.of L)
local notation "g" => Spec.algebraMap k L

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- An abelian scheme representing a relation quotient over a finite field
extension gives a representative of the original quotient over the ground field.
The descent datum is induced by the original quotient sheaf. -/
theorem isRepresentable_relationQuotient_of_finiteExtension_abelianScheme
    {R X : Over B} (p₁ p₂ : R ⟶ X) (A : AbelianScheme B')
    (r : (relationQuotientPresheaf ((Over.pullback g).map p₁)
      ((Over.pullback g).map p₂)).RepresentableBy A.toOver) :
    (relationQuotientPresheaf p₁ p₂).IsRepresentable := by
  let p := Spec.algebraMap k L
  have : IsFinite p := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite k L))
  have : Surjective p := inferInstanceAs (Surjective (Spec.algebraMap k L))
  have : Flat p := inferInstanceAs (Flat (Spec.algebraMap k L))
  have : LocallyOfFinitePresentation p := inferInstance
  have : IsLocallyNoetherian A.toScheme := LocallyOfFiniteType.isLocallyNoetherian A.toOver.hom
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : IsNoetherian A.toScheme := ⟨⟩
  let e := relationQuotientRestrictionRepresentableBy p p₁ p₂ r
  obtain ⟨U, hStable, hAffine, hCover⟩ := exists_stableQuasiAffineCover_of_finite_points
    e.descentDatum (exists_quasiAffineOpen_containing_finite_points_on_abelianScheme_over_field A)
  have hF : Presieve.IsSheaf (Scheme.fppfTopology.over B) (relationQuotientPresheaf p₁ p₂) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (schemeRelationQuotientSheaf p₁ p₂).property
  exact isRepresentable_of_fppf_stableQuasiAffineCover e hF U hStable hAffine (fun x ↦ ⟨x, hCover x⟩)

#print axioms isRepresentable_relationQuotient_of_finiteExtension_abelianScheme

end
end GonalityDensity
