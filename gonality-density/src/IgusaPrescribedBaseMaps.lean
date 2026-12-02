import IgusaPrescribedUniformizer
import IgusaPrescribedTranslation

/-! # The constant scalars in the two vertical comparison maps -/

open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

universe u

private theorem SpecMap_projModelBaseRingToFunctionField {L : Type u} [CommRing L] [IsDomain L]
    (W : WeierstrassCurve L) :
    Spec.map (CommRingCat.ofHom (Scheme.baseRingToFunctionField L W.projModel)) =
      W.projModel.fromSpecStalk (genericPoint W.projModel) ≫ W.projModelOver := by
  simpa only [over_projModel, Scheme.algebraMap_functionField_eq_baseRingToFunctionField] using
    (W.projModel.fromSpecStalk_genericPoint_comp_over (k := L)).symm

private theorem ringMap_eq_of_SpecMap_eq {A B : Type u} [CommRing A] [CommRing B]
    {f g : A →+* B} (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (E : WeierstrassCurve R) [E.IsElliptic]

private abbrev Eκ := E.map (residue R)
private abbrev iκ := E.projModelBaseChange (residue R)
private abbrev etaκ := genericPoint (Eκ E).projModel
private abbrev xi := iκ E (etaκ E)

omit [E.IsElliptic] in
/-- The selected vertical base map is the restriction of the projective model's structure
morphism to the vertical local spectrum. -/
theorem SpecMap_projModelVerticalBaseMap :
    Spec.map (CommRingCat.ofHom (projModelVerticalBaseMap E)) =
      E.projModel.fromSpecStalk (xi E) ≫ E.projModelOver := by
  let x := xi E
  let y : PrimeSpectrum R := E.projModelOver x
  change Spec.map ((CommRingCat.ofHom (algebraMap R (Localization.AtPrime y.asIdeal)) ≫
    (Spec.stalkIso (.of R) y).inv) ≫ E.projModelOver.stalkMap x) = _
  rw [Spec.algebraMap_stalkIso_inv (R := .of R) y, Spec.map_comp, ← Spec.fromSpecStalk_eq (.of R) y,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

omit [E.IsElliptic] in
/-- Reduction of a base scalar in the vertical local ring gives the corresponding residue scalar
in the affine function field of the special fibre. -/
theorem projModelVerticalReduction_comp_baseMap :
    (projModelVerticalReduction E).comp (projModelVerticalBaseMap E) =
      (algebraMap (ResidueField R) (Eκ E).toAffine.FunctionField).comp (residue R) := by
  have h : ((iκ E).stalkMap (etaκ E)).hom.comp (projModelVerticalBaseMap E) =
      (Scheme.baseRingToFunctionField (ResidueField R) (Eκ E).projModel).comp (residue R) := by
    apply ringMap_eq_of_SpecMap_eq
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      CommRingCat.ofHom_hom, SpecMap_projModelVerticalBaseMap, ← Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, projModelBaseChange_projModelOver,
      ← Category.assoc, ← SpecMap_projModelBaseRingToFunctionField]
  ext c
  change (Eκ E).projModelFunctionFieldEquiv
    (((iκ E).stalkMap (etaκ E)).hom (projModelVerticalBaseMap E c)) = _
  rw [show ((iκ E).stalkMap (etaκ E)).hom (projModelVerticalBaseMap E c) = _ from
    DFunLike.congr_fun h c, RingHom.comp_apply,
    projModelFunctionFieldEquiv_baseRingToFunctionField]
  rfl

omit [E.IsElliptic] in
private theorem algebraMap_stalk_comp_verticalBaseMap :
    let A := E.projModel.presheaf.stalk (xi E)
    (algebraMap A E.projModel.functionField).comp (projModelVerticalBaseMap E) =
      Scheme.baseRingToFunctionField R E.projModel := by
  dsimp only
  let X := E.projModel
  let x := xi E
  let r := CommRingCat.ofHom (projModelVerticalBaseMap E)
  let t := CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)
  have ht : Spec.map t ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  apply ringMap_eq_of_SpecMap_eq
  change Spec.map (r ≫ t) = _
  calc
    Spec.map (r ≫ t) = Spec.map t ≫ Spec.map r := Spec.map_comp _ _
    _ = Spec.map t ≫ (X.fromSpecStalk x ≫ E.projModelOver) :=
      congrArg (Spec.map t ≫ ·) (SpecMap_projModelVerticalBaseMap E)
    _ = X.fromSpecStalk (genericPoint X) ≫ E.projModelOver :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.projModelOver) ht)
    _ = _ := (SpecMap_projModelBaseRingToFunctionField E).symm

omit [IsDiscreteValuationRing R] [E.IsElliptic] in
private theorem projModelBaseChange_functionFieldMap_comp
    {F : Type u} [Field F] (f : R →+* F) [IsDominant (E.projModelBaseChange f)] :
    (E.projModelBaseChange f).functionFieldMap.hom.comp (Scheme.baseRingToFunctionField R E.projModel) =
      (Scheme.baseRingToFunctionField F (E.map f).projModel).comp f := by
  apply ringMap_eq_of_SpecMap_eq
  rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    CommRingCat.ofHom_hom, SpecMap_projModelBaseRingToFunctionField, ← Category.assoc,
    Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, projModelBaseChange_projModelOver,
    ← Category.assoc, ← SpecMap_projModelBaseRingToFunctionField]

variable (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

private abbrev EF := E.map (algebraMap R F)
private abbrev iF := E.projModelBaseChange (algebraMap R F)

omit [E.IsElliptic] in
/-- The generic embedding sends a base scalar in the vertical local ring to the same scalar
in the affine function field of the generic fibre. -/
theorem projModelVerticalGenericEmbedding_comp_baseMap :
    (projModelVerticalGenericEmbedding E F).comp (projModelVerticalBaseMap E) =
      (algebraMap F (EF E F).toAffine.FunctionField).comp (algebraMap R F) := by
  let A := E.projModel.presheaf.stalk (xi E)
  let t : A →+* E.projModel.functionField := algebraMap A E.projModel.functionField
  let e := (EF E F).projModelFunctionFieldEquiv
  change (e.toRingHom.comp ((iF E F).functionFieldMap.hom.comp t)).comp
    (projModelVerticalBaseMap E) = _
  rw [RingHom.comp_assoc, RingHom.comp_assoc, algebraMap_stalk_comp_verticalBaseMap,
    projModelBaseChange_functionFieldMap_comp]
  apply RingHom.ext
  intro c
  exact (EF E F).projModelFunctionFieldEquiv_baseRingToFunctionField (algebraMap R F c)

#print axioms projModelVerticalReduction_comp_baseMap
#print axioms projModelVerticalGenericEmbedding_comp_baseMap

end
end IgusaPrescribedPairing
