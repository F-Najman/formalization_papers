import TauCeti.RingTheory.Invariant.Basic
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-! # The norm of a parameter on a formal disk -/

open scoped PowerSeries
open PowerSeries

namespace Theorem13

section Norm
variable {A H k : Type*} [CommRing A] [Group H] [Fintype H] [MulSemiringAction H A]
  [Field k] (red : A →+* k⟦X⟧)

omit [Group H] [Fintype H] in
private theorem order_prod (s : Finset H) (f : H → k⟦X⟧) :
    (∏ g ∈ s, f g).order = ∑ g ∈ s, (f g).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert g s hg ih => rw [Finset.prod_insert hg, Finset.sum_insert hg, order_mul, ih]

/-- The order of the reduction of the orbit product of a parameter is the
sum of the reduced orders of its conjugates. -/
theorem orbitProd_reduction_order (t : A) :
    (red (TauCeti.orbitProd H t)).order = ∑ g : H, (red (g • t)).order := by
  change (red (∏ g : H, g • t)).order = _
  rw [map_prod, order_prod]

/-- If every conjugate reduces to a uniformizer, the orbit product is invariant
and has special-fibre order equal to the full group size. -/
theorem invariant_parameter_order (t : A) (ht : ∀ g : H, (red (g • t)).order = 1) :
    ∃ n : FixedPoints.subring A H, (red n).order = (Fintype.card H : ℕ∞) := by
  refine ⟨⟨TauCeti.orbitProd H t, FixedPoints.mem_subring.mpr fun g ↦
    TauCeti.smul_orbitProd H g t⟩, ?_⟩
  have he := orbitProd_reduction_order (H := H) red t
  change (red (TauCeti.orbitProd H t)).order = _
  rw [he]
  simp [ht]

/-- A ring action on the special-fibre formal disk preserves uniformizers.
This only uses that each group element acts by a ring automorphism. -/
theorem special_parameter_order [MulSemiringAction H k⟦X⟧] (t : A)
    (ht : red t = X) (hred : ∀ (g : H) (a : A), red (g • a) = g • red a) :
    ∃ n : FixedPoints.subring A H, (red n).order = (Fintype.card H : ℕ∞) := by
  apply invariant_parameter_order red t
  intro g
  rw [hred, ht]
  have hx : ¬ IsUnit (X : k⟦X⟧) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hd (h : H) : (X : k⟦X⟧) ∣ h • (X : k⟦X⟧) := by
    apply X_dvd_iff.mpr
    by_contra hn
    have hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
    have h' := hu.map (MulSemiringAction.toRingHom H k⟦X⟧ h⁻¹)
    exact hx (by simpa [smul_smul] using h')
  have hassoc : Associated (g • (X : k⟦X⟧)) X := by
    apply associated_of_dvd_dvd _ (hd g)
    have e := map_dvd (MulSemiringAction.toRingHom H k⟦X⟧ g) (hd g⁻¹)
    simpa [smul_smul] using e
  obtain ⟨u, hu⟩ := hassoc
  have hunit : (u : k⟦X⟧).order = 0 := order_zero_of_isUnit u.isUnit
  have e := congrArg PowerSeries.order hu
  rwa [order_mul, hunit, add_zero, order_X] at e

end Norm

#print axioms invariant_parameter_order
#print axioms special_parameter_order
end Theorem13
