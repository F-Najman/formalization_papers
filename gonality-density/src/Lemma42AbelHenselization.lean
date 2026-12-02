import Lemma42AbelGeometric
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.IsHenselization
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.RingTheory.Henselization.Noetherian

/-! # The generic curve of the ordinary henselization of a trait -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalitySpecialization

namespace Lemma42

noncomputable section

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The ordinary henselization of a discrete valuation ring at its maximal ideal. -/
abbrev henselTraitRing : Type u := Henselization.algebra (IsLocalRing.maximalIdeal R)

/-- The ordinary henselization of a trait is a domain. -/
theorem isDomain_henselTraitRing : IsDomain (henselTraitRing R) :=
  (StrictHenselization.fromHenselizationAlgEquiv R).toRingEquiv.toMulEquiv.isDomain _

local instance : IsDomain (henselTraitRing R) := isDomain_henselTraitRing R

/-- The ordinary henselization of a trait is again a discrete valuation ring. -/
theorem isDiscreteValuationRing_henselTraitRing : IsDiscreteValuationRing (henselTraitRing R) := by
  have : IsNoetherianRing (henselTraitRing R) := Henselization.isNoetherianRing (IsLocalRing.maximalIdeal R)
  exact IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq
    (Henselization.maximalIdeal_eq_extended (IsLocalRing.maximalIdeal R)).symm

private theorem henselToFraction_injective :
    Function.Injective ((algebraMap (henselTraitRing R) (FractionRing (henselTraitRing R))).comp
      (algebraMap R (henselTraitRing R))) := by
  have : Module.FaithfullyFlat R (henselTraitRing R) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (IsFractionRing.injective (henselTraitRing R) (FractionRing (henselTraitRing R))).comp
    (FaithfulSMul.algebraMap_injective R (henselTraitRing R))

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The canonical extension of the henselization map to the fraction fields. -/
def henselFractionMap : K →+* FractionRing (henselTraitRing R) :=
  IsFractionRing.lift (henselToFraction_injective R)

local notation "Rₕ" => henselTraitRing R
local notation "Kₕ" => FractionRing (henselTraitRing R)

private theorem henselFractionMap_algebraMap (r : R) :
    henselFractionMap R K (algebraMap R K r) = algebraMap Rₕ Kₕ (algebraMap R Rₕ r) :=
  IsFractionRing.lift_algebraMap (henselToFraction_injective R) r

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Both routes from the fraction field of the henselization to the original trait coincide. -/
theorem henselFractionBase_comp :
    Spec.algebraMap Rₕ Kₕ ≫ Spec.algebraMap R Rₕ =
      Spec.map (CommRingCat.ofHom (henselFractionMap R K)) ≫ Spec.algebraMap R K := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r ↦ (henselFractionMap_algebraMap R K r).symm

private def iteratedCurveBaseChangeIso {S T U C : Scheme.{u}} (f : C ⟶ S)
    (g : T ⟶ S) (h : U ⟶ T) :
    Over.mk (pullback.fst h (pullback.fst g f)) ≅ Over.mk (pullback.fst (h ≫ g) f) :=
  Over.isoMk (pullbackRightPullbackFstIso g f h) (pullbackRightPullbackFstIso_hom_fst g f h)

/-- The generic curve of the ordinary henselized model is identified over its fraction field
with the scalar extension of the original generic curve. -/
def henselGenericCurveIso {C : Scheme.{u}} (f : C ⟶ Spec (.of R)) :
    Over.mk (pullback.fst (Spec.algebraMap Rₕ Kₕ) (pullback.fst (Spec.algebraMap R Rₕ) f)) ≅
      Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (henselFractionMap R K)))
        (pullback.fst (Spec.algebraMap R K) f)) :=
  iteratedCurveBaseChangeIso f (Spec.algebraMap R Rₕ) (Spec.algebraMap Rₕ Kₕ) ≪≫
    eqToIso (congrArg (fun h ↦ Over.mk (pullback.fst h f)) (henselFractionBase_comp R K)) ≪≫
      (iteratedCurveBaseChangeIso f (Spec.algebraMap R K)
        (Spec.map (CommRingCat.ofHom (henselFractionMap R K)))).symm

local notation "κ" => IsLocalRing.ResidueField R
local notation "κₕ" => IsLocalRing.ResidueField (henselTraitRing R)

/-- The residue field of the ordinary henselization is the original residue field. -/
def henselResidueSpecIso : Spec (.of κ) ≅ Spec (.of κₕ) :=
  Scheme.Spec.mapIso (Henselization.residueFieldEquiv R).toRingEquiv.toCommRingCatIso.symm.op

set_option backward.isDefEq.respectTransparency false in
/-- This residue-field identification commutes with the maps to the original trait. -/
theorem henselResidueSpecIso_comp :
    (henselResidueSpecIso R).hom ≫ Spec.algebraMap Rₕ κₕ ≫ Spec.algebraMap R Rₕ =
      Spec.algebraMap R κ := by
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  change (Henselization.residueFieldEquiv R).symm
    (IsLocalRing.residue Rₕ (algebraMap R Rₕ r)) = IsLocalRing.residue R r
  rw [← Henselization.residueFieldEquiv_residue, AlgEquiv.symm_apply_apply]

/-- The special curve of the ordinary henselized model becomes the original
special curve under the canonical identification of the residue fields. -/
def henselSpecialCurveIso {C : Scheme.{u}} (f : C ⟶ Spec (.of R)) :
    Over.mk (pullback.fst (henselResidueSpecIso R).hom
        (pullback.fst (Spec.algebraMap Rₕ κₕ) (pullback.fst (Spec.algebraMap R Rₕ) f))) ≅
      Over.mk (pullback.fst (Spec.algebraMap R κ) f) :=
  iteratedCurveBaseChangeIso (pullback.fst (Spec.algebraMap R Rₕ) f)
      (Spec.algebraMap Rₕ κₕ) (henselResidueSpecIso R).hom ≪≫
    iteratedCurveBaseChangeIso f (Spec.algebraMap R Rₕ)
      ((henselResidueSpecIso R).hom ≫ Spec.algebraMap Rₕ κₕ) ≪≫
    eqToIso (congrArg (fun h ↦ Over.mk (pullback.fst h f))
      (by simpa only [Category.assoc] using henselResidueSpecIso_comp R))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The gonality hypothesis on the geometric special fibre is unchanged by ordinary
henselization. -/
theorem henselSpecial_geometricGonality_eq {C : Scheme.{u}} (f : C ⟶ Spec (.of R))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] :
    geometricGonality (pullback.fst (Spec.algebraMap Rₕ κₕ)
      (pullback.fst (Spec.algebraMap R Rₕ) f)) =
      geometricGonality (pullback.fst (Spec.algebraMap R κ) f) := by
  let p := pullback.fst (Spec.algebraMap R κ) f
  let q := pullback.fst (Spec.algebraMap Rₕ κₕ) (pullback.fst (Spec.algebraMap R Rₕ) f)
  let t := (henselResidueSpecIso R).hom
  let a := Spec.algebraMap κ (AlgebraicClosure κ)
  let E := (Over.pullback a).mapIso (henselSpecialCurveIso R f)
  let e : pullback a (pullback.fst t q) ≅ pullback a p :=
    pullbackSymmetry a (pullback.fst t q) ≪≫ (Over.forget _).mapIso E ≪≫
      (pullbackSymmetry a p).symm
  have he : e.hom ≫ pullback.fst a p = pullback.fst a (pullback.fst t q) := by
    change ((pullbackSymmetry a (pullback.fst t q)).hom ≫ E.hom.left ≫
      (pullbackSymmetry a p).inv) ≫ pullback.fst a p = _
    rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_fst,
      show E.hom.left ≫ pullback.snd p a = pullback.snd (pullback.fst t q) a from Over.w E.hom,
      pullbackSymmetry_hom_comp_snd]
  calc
    geometricGonality q = fieldMorphismGonality (pullback.fst (a ≫ t) q) :=
      (fieldMorphismGonality_eq_geometricGonality q (a ≫ t)).symm
    _ = fieldMorphismGonality (pullback.fst a (pullback.fst t q)) :=
      (fieldMorphismGonality_eq_of_isoOver (pullbackRightPullbackFstIso t q a)
        (pullbackRightPullbackFstIso_hom_fst t q a)).symm
    _ = geometricGonality p := fieldMorphismGonality_eq_of_isoOver e he

#print axioms isDomain_henselTraitRing
#print axioms isDiscreteValuationRing_henselTraitRing
#print axioms henselFractionBase_comp
#print axioms henselGenericCurveIso
#print axioms henselResidueSpecIso_comp
#print axioms henselSpecialCurveIso
#print axioms henselSpecial_geometricGonality_eq

end
end Lemma42
