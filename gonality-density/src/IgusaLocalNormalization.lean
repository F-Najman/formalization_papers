import IgusaResidualLocal
import IgusaIntegralCover
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! # The uncompleted local normalization of an Igusa cover -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaPrimitiveDivisor
open scoped TensorProduct
namespace IgusaLocalNormalization
noncomputable section
universe u

variable {X S : Scheme.{u}} {A : Type u} [CommRing A] (f : X ⟶ S) (g : Spec (.of A) ⟶ S)

/-- The ring of a finite cover over a local base, before completing. -/
abbrev localRing := Γ(pullback f g, ⊤)
abbrev localAlgebra : Algebra A (localRing f g) := affineAlgebra (pullback.snd f g)

/-- Descent along a faithfully flat test disc identifies the entire ring of the fibre
over the local base as a DVR, not merely a localization corresponding to a chosen branch. -/
theorem local_dvr [IsDomain A] [IsDiscreteValuationRing A] [IsFinite f] [Flat f]
    {D C : Type u} [CommRing D] [Algebra A D] [Module.FaithfullyFlat A D]
    [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    {π : Spec (.of C) ⟶ X} {q : Spec (.of C) ⟶ Spec (.of D)}
    (H : IsPullback π q f (Spec.map (CommRingCat.ofHom (algebraMap A D)) ≫ g)) :
    ∃ (_ : IsDomain (localRing f g)), IsDiscreteValuationRing (localRing f g) := by
  let t := pullback.snd f g
  let B := localRing f g
  let := localAlgebra f g
  have : IsFinite t := inferInstanceAs (IsFinite (pullback.snd f g))
  have : Flat t := inferInstanceAs (Flat (pullback.snd f g))
  have : Module.Finite A B := affineAlgebra_finite t
  have : Module.Flat A B := affineAlgebra_flat t
  let e := affineAlgebra_tensorEquiv t (H.of_right' (IsPullback.of_hasPullback f g)) (Iso.refl _)
  have : IsDomain (B ⊗[A] D) := e.toMulEquiv.isDomain_iff.mpr inferInstance
  exact IgusaDiscDescent.dvr_of_test B (_root_.IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm)

/-- In an integral cover the pullback along a dominant preimmersion has the
same rational functions. -/
theorem birational_preimmersion {Y X : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : Y ⟶ X) [IsDominant j] [IsPreimmersion j] : IsIso j.functionFieldMap := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨j.functionFieldMap.hom.injective, ?_⟩
  let e := X.presheaf.stalkCongr (Inseparable.of_eq j.genericPoint_eq_of_isDominant.symm)
  have he : e.hom ≫ j.stalkMap (genericPoint Y) = j.functionFieldMap := by
    rw [TopCat.Presheaf.stalkCongr_hom, Scheme.Hom.functionFieldMap]
  rw [← he]
  exact (j.stalkMap_surjective _).comp (ConcreteCategory.bijective_of_isIso e.hom).surjective

variable [IsIntegral X] [IsReduced S] [IsDominant g] [QuasiCompact g] [IsPreimmersion g]
  [IsFinite f] [Flat f]

omit [IsIntegral X] [IsPreimmersion g] [IsFinite f] in
private theorem pullback_dominant : IsDominant (pullback.fst f g) := by
  have := IsSchemeTheoreticallyDominant.of_isDominant g
  infer_instance

/-- The descended DVR has the function field of the original global cover as its fraction field.
Its embedding is the germ of a section followed by inverse pullback on function fields. -/
theorem global_fractionRing [IsDomain (localRing f g)] :
    ∃ a : Algebra (localRing f g) X.functionField, @IsFractionRing (localRing f g) _ _ _ a := by
  let T := pullback f g
  let j := pullback.fst f g
  let B := localRing f g
  have : IsAffine T := isAffine_of_isAffineHom (pullback.snd f g)
  have : IsIntegral T := IsIntegral.of_isIso T.isoSpec.inv
  have : IsDominant j := pullback_dominant f g
  have : IsIso j.functionFieldMap := birational_preimmersion j
  let e := j.functionFieldEquiv.symm
  have : IsFractionRing B T.functionField := functionField_isFractionRing_of_isAffineOpen T ⊤ (isAffineOpen_top _)
  let a := (e.toRingHom.comp (algebraMap B T.functionField)).toAlgebra
  let _ := a
  let u : T.functionField ≃ₐ[B] X.functionField := { __ := e, commutes' := fun _ => rfl }
  exact ⟨a, IsLocalization.isLocalization_of_algEquiv _ u⟩

end
end IgusaLocalNormalization
