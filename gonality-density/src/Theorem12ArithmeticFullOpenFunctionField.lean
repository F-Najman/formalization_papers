import Theorem12ArithmeticFullOpenAffine
import Mathlib.RingTheory.Localization.BaseChange

/-! The fraction field of an affine chart and the function field of its generic fibre. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti
open scoped TensorProduct nonZeroDivisors

namespace TheoremTwelve.ArithmeticFull
noncomputable section

universe u

variable (R A : Type u) [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
  [Module.Flat R A]

local notation "K" => FractionRing R
local notation "F" => FractionRing A
local notation "C" => (K ⊗[R] A)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem genericTransportSubmonoid_le :
    Algebra.algebraMapSubmonoid A (nonZeroDivisors R) ≤ nonZeroDivisors A := by
  rintro _ ⟨r, hr, rfl⟩
  have hf : Function.Injective (algebraMap R A) := FaithfulSMul.algebraMap_injective R A
  exact mem_nonZeroDivisors_of_ne_zero (fun h ↦
    nonZeroDivisors.ne_zero hr (hf (h.trans (map_zero _).symm)))

instance genericTensor_isDomain : IsDomain C :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (genericTransportSubmonoid_le R A)

variable [Algebra (FractionRing R) (FractionRing A)] [IsScalarTower R (FractionRing R) (FractionRing A)]

private def genericTensorToFraction : C →ₐ[K] F :=
  AlgHom.liftEquiv R K A F (IsScalarTower.toAlgHom R A F)

private instance genericTensor_algebra : Algebra C F :=
  (genericTensorToFraction R A).toRingHom.toAlgebra

private instance genericTensor_towerA : IsScalarTower A C F :=
  .of_algebraMap_eq fun a ↦ by
    change algebraMap A F a = genericTensorToFraction R A (1 ⊗ₜ[R] a)
    simp [genericTensorToFraction]

private instance genericTensor_towerK : IsScalarTower K C F :=
  .of_algebraMap_eq fun r ↦ ((genericTensorToFraction R A).commutes r).symm

private instance genericTensor_fraction : IsFractionRing C F :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) C F

/-- On an integral affine chart, the fraction field is the function field after passage to the
generic fibre, with its canonical generic coefficient algebra. -/
def genericTensorFunctionFieldEquiv :
    letI : (Spec (.of C)).Over (Spec (.of K)) := ⟨Spec.algebraMap K C⟩
    (Spec (.of C)).functionField ≃ₐ[K] F := by
  let _ : (Spec (.of C)).Over (Spec (.of K)) := ⟨Spec.algebraMap K C⟩
  let i : Spec (.of C) ⟶ Spec (.of C) := 𝟙 _
  exact i.functionFieldAlgEquivOfIsOpenImmersion (k := K) (R := C)
    (Y := Spec (.of C)) (Category.id_comp _) F

#print axioms genericTensorFunctionFieldEquiv

end
end TheoremTwelve.ArithmeticFull
