import TateKummerCuspGeometry
import Mathlib.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# The formal Tate coordinate on the arithmetic infinity chart

The completion of the polynomial chart at its zero-section ideal is a formal disk.
Under the Tate coordinate, the image of the polynomial variable is the integral
reciprocal-j series. This comparison works over the arithmetic coefficient ring itself.
-/

open scoped PowerSeries
open TauCeti

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (R : Type*) [CommRing R]

private abbrev infinityChartIdeal : Ideal (Polynomial R) := Ideal.span {Polynomial.X}

private def univariateToOneVariable : Polynomial R ≃ₐ[R] MvPolynomial Unit R :=
  (MvPolynomial.uniqueAlgEquiv R Unit).symm

private theorem univariateToOneVariable_X : univariateToOneVariable R Polynomial.X = MvPolynomial.X () := by
  change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ()) Polynomial.X = _
  exact Polynomial.eval₂_X _ _

private theorem infinityChartIdeal_map :
    (infinityChartIdeal R).map (univariateToOneVariable R) = MvPolynomial.idealOfVars Unit R := by
  rw [infinityChartIdeal, Ideal.map_span, Set.image_singleton, univariateToOneVariable_X]
  congr 1
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨i, hi⟩ ↦ by cases i; exact hi.symm⟩

/-- The completion of the infinity-chart polynomial ring along the infinity section,
expressed in the Tate parameter. -/
def infinityChartCompletionTateEquiv :
    AdicCompletion (infinityChartIdeal R) (Polynomial R) ≃+* R⟦X⟧ :=
  (AdicCompletion.congrₐ (univariateToOneVariable R) (infinityChartIdeal_map R)).toRingEquiv.trans
    ((MvPowerSeries.toAdicCompletionAlgEquiv Unit R).symm.toRingEquiv.trans
      (tateReciprocalJCoordinate R).substAlgEquiv.toRingEquiv)

/-- The infinity-chart coordinate is sent to the reciprocal Tate j-series in the completed
arithmetic base. -/
theorem infinityChartCompletionTateEquiv_coordinate :
    infinityChartCompletionTateEquiv R (AdicCompletion.of (infinityChartIdeal R) (Polynomial R) Polynomial.X) =
      PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ := by
  have hX : (MvPowerSeries.toAdicCompletionAlgEquiv Unit R).symm
      (AdicCompletion.of (MvPolynomial.idealOfVars Unit R) (MvPolynomial Unit R) (MvPolynomial.X ())) =
        (PowerSeries.X : R⟦X⟧) := by
    apply (MvPowerSeries.toAdicCompletionAlgEquiv Unit R).injective
    rw [AlgEquiv.apply_symm_apply, MvPowerSeries.toAdicCompletionAlgEquiv_apply,
      PowerSeries.X_apply, ← MvPolynomial.coe_X, MvPowerSeries.toAdicCompletion_coe]
  change (tateReciprocalJCoordinate R).substAlgEquiv
    ((MvPowerSeries.toAdicCompletionAlgEquiv Unit R).symm
      ((AdicCompletion.congrₐ (univariateToOneVariable R) (infinityChartIdeal_map R))
        (AdicCompletion.of (infinityChartIdeal R) (Polynomial R) Polynomial.X))) = _
  rw [AdicCompletion.congrₐ_of, univariateToOneVariable_X, hX]
  exact tateReciprocalJCoordinate_subst_X R

#print axioms infinityChartCompletionTateEquiv
#print axioms infinityChartCompletionTateEquiv_coordinate

end
end NajmanSupersingular.YOneModel
