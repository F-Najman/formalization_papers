import DensityMordellLangProductFunctionFieldGeneration
import Mathlib.RingTheory.Algebraic.Integral

namespace GonalityDensity

attribute [local instance] FractionRing.liftAlgebra

/-- A finite dominant projection on the actual chart gives the needed finite
extension of its parameter fraction field, and preserves the original
generating coordinate family in that fraction field. -/
theorem finite_fractionField_of_chartProjection
    {k R A I : Type*} [Field k] [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra k R] [Algebra k A]
    (f : R →ₐ[k] A) (hf : f.toRingHom.Finite) (hi : Function.Injective f)
    (x : I → A) (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    letI : Algebra R A := f.toRingHom.toAlgebra
    letI : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
    let K := FractionRing R
    let L := FractionRing A
    Module.Finite K L ∧ Algebra.adjoin K (Set.range (fun i ↦ algebraMap A L (x i))) = ⊤ := by
  intro K L
  letI : Algebra R A := f.toRingHom.toAlgebra
  letI : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  haveI : Module.Finite R A := RingHom.finite_algebraMap.mp hf
  letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  haveI : Module.Finite K L := inferInstance
  exact ⟨inferInstance,adjoin_image_eq_top_of_coordinate_domain (k := k) x hx⟩

end GonalityDensity

#print axioms GonalityDensity.finite_fractionField_of_chartProjection
