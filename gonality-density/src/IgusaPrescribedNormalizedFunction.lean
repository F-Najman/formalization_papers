import IgusaPrescribedBaseMaps
import IgusaPrescribedModelDivisor
import IgusaPrescribedSplitPrincipal

/-! # A common unit for the generic and special Weierstrass function fields -/
open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
namespace IgusaPrescribedPairing
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (E : WeierstrassCurve R) [E.IsElliptic] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
private abbrev ki := E.projModelBaseChange (residue R)
private abbrev kj := E.projModelBaseChange (algebraMap R F)
private abbrev Eκ := E.map (residue R)
private abbrev EF := E.map (algebraMap R F)
private abbrev ξ := ki E (genericPoint (Eκ E).projModel)
private abbrev A := E.projModel.presheaf.stalk (ξ E)

private instance : IsOpenImmersion (kj E F) :=
  MorphismProperty.of_isPullback (E.isPullback_projModelBaseChange _).flip
    (isOpenImmersion_Spec_map_fractionRing R F)

omit [E.IsElliptic] in
/-- Every generic-fibre principal divisor has a defining function that is
a unit in the actual vertical local ring of the projective model. -/
theorem exists_projModelVerticalUnit
    (f : (EF E F).toAffine.FunctionFieldˣ) :
    ∃ g : (A E)ˣ, Divisor.principal (EF E F).toAffine.isFunctionField
      (Units.map (projModelVerticalGenericEmbedding E F).toMonoidHom g) =
      Divisor.principal (EF E F).toAffine.isFunctionField f := by
  let L := (EF E F).toAffine.FunctionField
  let φ := projModelVerticalGenericEmbedding E F
  let : Algebra (A E) L := φ.toAlgebra
  let e := (asIso (kj E F).functionFieldMap).commRingCatIsoToRingEquiv.trans
    (EF E F).projModelFunctionFieldEquiv
  let ea : E.projModel.functionField ≃ₐ[A E] L := { e with commutes' := fun _ => rfl }
  let : IsFractionRing (A E) L := IsFractionRing.of_algEquiv ea
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨hD,hg⟩ := projModelVertical_isDVR_uniformizer E π hπ
  let : IsDiscreteValuationRing (A E) := hD
  obtain ⟨g,_,_,hd⟩ := exists_dvrUnit_with_same_principalDivisor (EF E F).toAffine.isFunctionField
    hg (DFunLike.congr_fun (projModelVerticalGenericEmbedding_comp_baseMap E F) π) f
  exact ⟨g,hd⟩

/-- For a difference of horizontal Cartier divisors, a generic affine
divisor equality for a normalized function implies the corresponding
equality of actual affine function-field divisors on the special fibre. -/
theorem projModel_affine_principal_specializes
    (I J : E.projModel.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIg : (I.comap (kj E F)).IsEffectiveCartier) (hJg : (J.comap (kj E F)).IsEffectiveCartier)
    (hIs : (I.comap (ki E)).IsEffectiveCartier) (hJs : (J.comap (ki E)).IsEffectiveCartier)
    (g : (A E)ˣ)
    (hg : Divisor.principal (EF E F).toAffine.isFunctionField
      (Units.map (projModelVerticalGenericEmbedding E F).toMonoidHom g) =
        projModelCartierToAffineDivisor (EF E F) (hIg.toCartierDivisor - hJg.toCartierDivisor)) :
    Divisor.principal (Eκ E).toAffine.isFunctionField
      (Units.map (projModelVerticalReduction E).toMonoidHom g) =
        projModelCartierToAffineDivisor (Eκ E) (hIs.toCartierDivisor - hJs.toCartierDivisor) := by
  let : IsRegular (EF E F).projModel := IsRegular.of_smooth (EF E F).projModelOver
  have H : Function.Injective (projModelCartierToAffineDivisor (EF E F)) :=
    (Finsupp.domCongr (EF E F).projModelCodimensionOnePointEquivPlace).injective.comp
      CartierDivisor.toWeilDivisor_injective
  have h := projModel_principal_specializes E F I J hI hJ hIg hJg hIs hJs g (H (by
    rw [projModelCartierToAffineDivisor_principal]
    exact hg))
  rw [← h, projModelCartierToAffineDivisor_principal]
  rfl

#print axioms exists_projModelVerticalUnit
#print axioms projModel_affine_principal_specializes
end
end IgusaPrescribedPairing

