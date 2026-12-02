import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.RingEquiv

/-!
# Tame root charts and their special fibres

For a local coefficient ring `R` with residue field `κ`, reducing the chart
`R[[q]][t]/(t^e - q)` coefficientwise gives `κ[[q]][t]/(t^e - q)`.
For `e > 0` the latter is a regular local ring. This is the local-algebra
step for good reduction at a cusp described by such a chart.
-/

open scoped PowerSeries TensorProduct
open TauCeti

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (R : Type*) [CommRing R] [IsLocalRing R]

abbrev CuspCoefficients := IsLocalRing.ResidueField R

abbrev cuspRootCover (e : ℕ) := standardTameCover R⟦X⟧ PowerSeries.X e

/-- The coefficientwise reduction map on the power-series ring of the base chart. -/
abbrev cuspCoefficientReduction : R⟦X⟧ →+* (CuspCoefficients R)⟦X⟧ :=
  PowerSeries.map (IsLocalRing.residue R)

/-- The reduced ring of coefficients is a power-series ring over the residue field. -/
def cuspCoefficientQuotientEquiv [IsNoetherianRing R] :
    (R⟦X⟧ ⧸ (IsLocalRing.maximalIdeal R).map PowerSeries.C) ≃+* (CuspCoefficients R)⟦X⟧ := by
  have hker : RingHom.ker (cuspCoefficientReduction R) = (IsLocalRing.maximalIdeal R).map PowerSeries.C := by
    rw [PowerSeries.ker_map_of_fg _ (IsNoetherian.noetherian _), IsLocalRing.ker_residue]
  exact (Ideal.quotEquivOfEq hker.symm).trans <|
    RingHom.quotientKerEquivOfSurjective
      (PowerSeries.map_surjective _ (IsLocalRing.residue_surjective (R := R)))

local instance : Algebra R⟦X⟧ (CuspCoefficients R)⟦X⟧ := (cuspCoefficientReduction R).toAlgebra

/-- The special fibre of a root chart, formed by base change to the residue coefficient
ring, is the same root chart over the residue field. -/
def cuspRootCover_reductionEquiv (e : ℕ) :
    (CuspCoefficients R)⟦X⟧ ⊗[R⟦X⟧] cuspRootCover R e ≃ₐ[(CuspCoefficients R)⟦X⟧]
      cuspRootCover (CuspCoefficients R) e := by
  have hq : algebraMap R⟦X⟧ (CuspCoefficients R)⟦X⟧ PowerSeries.X = PowerSeries.X :=
    PowerSeries.map_X _
  unfold cuspRootCover
  rw [← hq]
  exact standardTameCoverBaseChangeAlgEquiv ((CuspCoefficients R)⟦X⟧) (PowerSeries.X : R⟦X⟧) e

/-- All positive-degree root charts over a residue field are regular at the cusp. -/
theorem cuspRootCover_isRegularLocalRing_field (K : Type*) [Field K] {e : ℕ} (he : e ≠ 0) :
    IsRegularLocalRing (cuspRootCover K e) := by
  have hX : (PowerSeries.X : K⟦X⟧) ∈ IsLocalRing.maximalIdeal K⟦X⟧ := by
    refine (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦ ?_
    simpa using PowerSeries.isUnit_iff_constantCoeff.mp h
  have hX₀ : (PowerSeries.X : K⟦X⟧) ∈ nonZeroDivisors K⟦X⟧ :=
    mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero
  have : IsRegularRing (K⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : K⟦X⟧)}) :=
    IsRegularRing.of_ringEquiv (PowerSeries.quotientSpanXAlgEquiv K).symm.toRingEquiv
  exact standardTameCover_isRegularLocalRing hX hX₀ he

/-- The mixed-characteristic root chart has a regular local special fibre for every
positive degree. In the modular application all tame ramification exponents are positive. -/
theorem cuspRootCover_reduction_regular {e : ℕ} (he : e ≠ 0) :
    IsRegularLocalRing ((CuspCoefficients R)⟦X⟧ ⊗[R⟦X⟧] cuspRootCover R e) := by
  have := cuspRootCover_isRegularLocalRing_field (CuspCoefficients R) he
  exact .of_ringEquiv (cuspRootCover_reductionEquiv R e).symm.toRingEquiv

/-- If the completed local ring of a special fibre at a cusp is a root chart over a
field, the uncompleted local ring is regular as well. -/
theorem regular_of_completed_specialCusp {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {K : Type*} [Field K] {e : ℕ} (he : e ≠ 0)
    (cuspChart : AdicCompletion (IsLocalRing.maximalIdeal A) A ≃+* cuspRootCover K e) :
    IsRegularLocalRing A := by
  have := cuspRootCover_isRegularLocalRing_field K he
  have : IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) :=
    .of_ringEquiv cuspChart.symm
  exact (TauCeti.AdicCompletion.isRegularLocalRing_iff le_rfl).mp inferInstance

#print axioms cuspCoefficientQuotientEquiv
#print axioms cuspRootCover_reductionEquiv
#print axioms cuspRootCover_reduction_regular
#print axioms regular_of_completed_specialCusp

end
end NajmanSupersingular.YOneModel
