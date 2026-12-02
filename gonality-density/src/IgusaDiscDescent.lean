import IgusaResidualDisc
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.KrullDimension.Integral
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.NumberTheory.RamificationInertia.Tower

/-! # Descent of the primitive DVR from a test disc

A local map from a DVR to a domain which takes a parameter to a nonzero
element is faithfully flat. A finite flat cover whose pullback along that
map is a primitive Igusa chart is itself a DVR and hence is the normalization
in its fraction field.
-/

open TauCeti IsLocalRing
open scoped TensorProduct PowerSeries
namespace IgusaDiscDescent
noncomputable section
variable {A D : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing D] [IsDomain D] [Algebra A D]

/-- A test family detects an injection on the modular DVR once any uniformizer
has nonzero image. -/
theorem injective_of_parameter {a : A} (ha : Irreducible a)
    (ht : algebraMap A D a ≠ 0) : Function.Injective (algebraMap A D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn ha
  rw [map_mul, map_pow] at hx
  exact mul_ne_zero ((u.isUnit.map (algebraMap A D)).ne_zero) (pow_ne_zero n ht) hx

/-- A simple zero in the test family ensures faithful flatness over the source DVR. -/
theorem faithfullyFlat_of_simple_zero [IsLocalRing D] [IsLocalHom (algebraMap A D)]
    {a : A} (ha : Irreducible (algebraMap A D a)) : Module.FaithfullyFlat A D := by
  have : Module.IsTorsionFree A D := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (injective_of_parameter (ha.of_map) ha.ne_zero)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

variable (B : Type*) [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Flat A B]

omit [IsDomain D] in
/-- A finite flat algebra over a DVR is a single normal branch if its faithfully
flat pullback is a DVR. -/
theorem dvr_of_test [Module.FaithfullyFlat A D]
    [hd : IsDomain (B ⊗[A] D)] (hv : IsDiscreteValuationRing (B ⊗[A] D)) :
    ∃ (_ : IsDomain B), IsDiscreteValuationRing B := by
  let : IsDiscreteValuationRing (B ⊗[A] D) := hv
  have : IsRegularLocalRing B := TauCeti.IsRegularLocalRing.of_faithfullyFlat (S := B ⊗[A] D)
  have : IsDomain B := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  exact ⟨inferInstance, TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
    ((TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A)).trans
      (IsDiscreteValuationRing.ringKrullDim_eq_one A))⟩

/-- A comparison on a transverse disc suffices to identify the original finite flat
algebra with its normalization, without comparing completed fraction fields. -/
theorem normalization_of_primitive_chart [IsLocalRing D] [IsLocalHom (algebraMap A D)]
    {a : A} (ha : Irreducible (algebraMap A D a))
    {g : PowerSeries D} {n : ℕ} (H : IgusaPrimitiveChart.Chart g n)
    (e : B ⊗[A] D ≃+* IgusaPrimitiveChart.ChartRing g)
    {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L] :
    ∃ (_ : IsDomain B), IsDiscreteValuationRing B ∧ IsIntegralClosure B A L := by
  have : Module.FaithfullyFlat A D := faithfullyFlat_of_simple_zero ha
  have : IsDomain (IgusaPrimitiveChart.ChartRing g) := H.domain
  have : IsDiscreteValuationRing (IgusaPrimitiveChart.ChartRing g) := H.dvr
  have : IsDomain (B ⊗[A] D) := e.toMulEquiv.isDomain_iff.mpr inferInstance
  have hV : IsDiscreteValuationRing (B ⊗[A] D) := _root_.IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  obtain ⟨hB,hBv⟩ := dvr_of_test B hV
  let : IsDomain B := hB
  let : IsDiscreteValuationRing B := hBv
  let := Algebra.IsIntegral.of_finite A B
  exact ⟨hB, hBv, IsIntegralClosure.of_isIntegrallyClosed B A L⟩

/-- Over a geometric point of the base curve the descended branch has residue
degree one. Its ramification index is therefore the whole rank of the cover. -/
theorem geometric_ramification [IsDomain B] [IsDiscreteValuationRing B]
    [IsAlgClosed (ResidueField A)] :
    (maximalIdeal B).ramificationIdx A = Module.finrank A B ∧
      (maximalIdeal B).inertiaDeg A = 1 := by
  let : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let : IsLocalHom (algebraMap A B) := (algebraMap_isIntegral_iff.mpr inferInstance).isLocalHom
    (FaithfulSMul.algebraMap_injective A B)
  have hf : (maximalIdeal B).inertiaDeg A = 1 := by
    rw [TauCeti.IsLocalRing.inertiaDeg_maximalIdeal]
    let e := AlgEquiv.ofBijective (Algebra.ofId (ResidueField A) (ResidueField B))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact e.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)
  have he := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_eq_finrank_of_isLocalRing
    A (S := B)
  exact ⟨by simpa only [hf, mul_one] using he, hf⟩

end
end IgusaDiscDescent
