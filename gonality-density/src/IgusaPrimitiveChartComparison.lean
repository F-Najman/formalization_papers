import IgusaPrimitiveChart
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Comparing a finite affine algebra with the primitive chart

The indicated coordinate generates the Eisenstein chart as an algebra. A map from a
finite free affine coordinate ring of the same rank into the chart is an isomorphism
once that coordinate has a preimage. The chart is the integral closure in its fraction field.
-/

open IsLocalRing
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

variable {A : Type*} [CommRing A]
  {g : A⟦X⟧} {d : ℕ}

/-- An affine algebra of the same finite rank agrees with the primitive chart if its natural map
carries an affine coordinate to the formal coordinate. -/
def Chart.algEquivOfCoordinate (h : Chart g d)
    {B : Type*} [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Free A B]
    (hd : Module.finrank A B = d) (f : B →ₐ[A] ChartRing g) (b : B)
    (hb : f b = coordinate g) : B ≃ₐ[A] ChartRing g := by
  have : Module.Finite A (ChartRing g) := h.finite
  have : Module.Free A (ChartRing g) := h.free
  have hf : Function.Surjective f := by
    have hc : coordinate g ∈ f.range := ⟨b, hb⟩
    exact (AlgHom.range_eq_top (f := f)).mp (top_le_iff.mp
      (h.generated ▸ Algebra.adjoin_le (S := f.range)
        (Set.singleton_subset_iff.mpr hc)))
  have hb' : Function.Bijective f.toLinearMap :=
    OrzechProperty.bijective_of_surjective_of_finrank_le f.toLinearMap hf
      (by rw [hd, h.rank_eq])
  exact AlgEquiv.ofBijective f hb'

@[simp] theorem Chart.algEquivOfCoordinate_apply (h : Chart g d)
    {B : Type*} [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Free A B]
    (hd : Module.finrank A B = d) (f : B →ₐ[A] ChartRing g) (b : B)
    (hb : f b = coordinate g) (x : B) :
    h.algEquivOfCoordinate hd f b hb x = f x := rfl

/-- In a specified fraction field of the chart, the chart is the integral closure of the base. -/
theorem Chart.isIntegralClosure (h : Chart g d) {K : Type*} [Field K]
    [Algebra (ChartRing g) K] [IsFractionRing (ChartRing g) K]
    [Algebra A K] [IsScalarTower A (ChartRing g) K] :
    IsIntegralClosure (ChartRing g) A K := by
  have : IsDomain (ChartRing g) := h.domain
  have : IsDiscreteValuationRing (ChartRing g) := h.dvr
  have : Module.Finite A (ChartRing g) := h.finite
  have := Algebra.IsIntegral.of_finite A (ChartRing g)
  exact IsIntegralClosure.of_isIntegrallyClosed (ChartRing g) A K

end
end IgusaPrimitiveChart
