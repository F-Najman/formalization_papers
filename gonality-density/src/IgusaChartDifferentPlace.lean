import TauCeti.FieldTheory.FunctionField.Different.Localization
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Reading local DVR invariants at function-field places
-/

open TauCeti IsDedekindDomain IsLocalRing

namespace IgusaDifferentPlace

section Center

variable {k' F' C : Type*} [Field k'] [Field F'] [Algebra k' F']
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Algebra C F'] [IsFractionRing C F']

/-- A function-field place finite on a DVR has its centre at the maximal ideal.
In particular, containment of the DVR in its valuation ring suffices. -/
theorem center_asIdeal_eq_maximalIdeal (P' : Place k' F')
    (hC : ∀ c : C, algebraMap C F' c ∈ P'.integers) :
    (P'.center hC).asIdeal = maximalIdeal C :=
  IsLocalRing.eq_maximalIdeal ((P'.center hC).isPrime.isMaximal (P'.center hC).ne_bot)

end Center

section Extension

variable (k F : Type*) {k' F' B C : Type*}
  [Field k] [Field k'] [Field F] [Field F']
  [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra k F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [FiniteDimensional F F']
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Algebra B F] [IsFractionRing B F] [Algebra C F'] [IsFractionRing C F']
  [Algebra B C] [Algebra B F'] [IsScalarTower B C F'] [IsScalarTower B F F']

include k in
/-- The ramification index of a place finite on the upper DVR is the ramification
index of the extension of DVRs. -/
theorem ramificationIdx_eq_dvr (P' : Place k' F')
    (hC : ∀ c : C, algebraMap C F' c ∈ P'.integers) :
    Place.ramificationIdx F P' = (maximalIdeal C).ramificationIdx B := by
  rw [P'.ramificationIdx_eq_ramificationIdx_center (R := B) k F hC,
    center_asIdeal_eq_maximalIdeal P' hC]

/-- The relative degree of a place finite on the upper DVR is the inertia degree
of the extension of DVRs. -/
theorem relativeDegree_eq_dvr (P' : Place k' F')
    (hC : ∀ c : C, algebraMap C F' c ∈ P'.integers) :
    Place.relativeDegree k F P' = (maximalIdeal C).inertiaDeg B := by
  rw [P'.relativeDegree_eq_inertiaDeg_center (R := B) k F hC,
    center_asIdeal_eq_maximalIdeal P' hC]

/-- The algebraic different of the finite DVR model computes the different
exponent of every function-field place finite on that model. -/
theorem differentExponent_eq_of_differentIdeal
    [Algebra.IsSeparable F F'] [IsIntegralClosure C B F'] [Module.IsTorsionFree B C]
    (P' : Place k' F') (hC : ∀ c : C, algebraMap C F' c ∈ P'.integers)
    {d : ℕ} (hd : differentIdeal B C = maximalIdeal C ^ d) :
    Place.differentExponent k F P' = d := by
  rw [Place.differentExponent_eq_multiplicity_center (B := B) (C := C) (k := k) (F := F)
    P' hC, center_asIdeal_eq_maximalIdeal P' hC, hd]
  exact multiplicity_pow_self (IsDiscreteValuationRing.not_a_field C)
    (Ideal.isUnit_iff.not.mpr (maximalIdeal.isMaximal C).ne_top) d

/-- A finite normal DVR extension is an integral-closure model, so finiteness
of the place on the upper DVR suffices to read the exponent there. -/
theorem differentExponent_eq_of_finite_dvr
    [Algebra.IsSeparable F F'] [Module.Finite B C] [Module.IsTorsionFree B C]
    (P' : Place k' F') (hC : ∀ c : C, algebraMap C F' c ∈ P'.integers)
    {d : ℕ} (hd : differentIdeal B C = maximalIdeal C ^ d) :
    Place.differentExponent k F P' = d := by
  let _ : Algebra.IsIntegral B C := Algebra.IsIntegral.of_finite B C
  let _ : IsIntegralClosure C B F' := IsIntegralClosure.of_isIntegrallyClosed C B F'
  exact differentExponent_eq_of_differentIdeal k F P' hC hd

end Extension

#print axioms differentExponent_eq_of_finite_dvr
#print axioms ramificationIdx_eq_dvr
#print axioms relativeDegree_eq_dvr

end IgusaDifferentPlace
