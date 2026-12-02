import TateCanonicalAffineCompletion
import TateFiniteAlgebraCompletion
import TateCanonicalInfinityParameter

/-!
# The actual canonical arithmetic chart as an adic completion

Completing the finite arithmetic infinity chart along its inverse-j section
agrees with the canonical pullback over the formal Tate disk. Its complete
inverse-j coordinate is the Tate parameter times a unit.
-/

open TauCeti
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section


private abbrev polynomialInfinityIdeal (R : Type) [CommRing R] : Ideal (Polynomial R) :=
  Ideal.span {Polynomial.X}

private abbrev polynomialInfinityCompletion (R : Type) [CommRing R] :=
  AdicCompletion (polynomialInfinityIdeal R) (Polynomial R)

private abbrev polynomialInfinityCompletionAlgebra (R : Type) [CommRing R] :
    Algebra (Polynomial R) (polynomialInfinityCompletion R) :=
  inferInstance

variable (N : ℕ) [NeZero N]

local notation "TateCoefficients" => PrimeToLevelRing N
local notation "InverseJPolynomial" => Polynomial (PrimeToLevelRing N)
local notation "InverseJChartRing" => modularInfinityChartRing N
local notation "BaseInverseJIdeal" => polynomialInfinityIdeal (PrimeToLevelRing N)
local notation "CompletedBase" => polynomialInfinityCompletion (PrimeToLevelRing N)
local notation "ExtendedInverseJIdeal" => Ideal.map (@algebraMap InverseJPolynomial InverseJChartRing _ _ (modularInfinityChartRing_algebra N)) BaseInverseJIdeal
local notation "ChartInverseJIdeal" => Ideal.span (Set.singleton (modularInfinityParameter N))

local instance inverseJPolynomialCompletionAlgebra : Algebra InverseJPolynomial CompletedBase :=
  polynomialInfinityCompletionAlgebra TateCoefficients

local instance inverseJPolynomialCompletionModule : Module InverseJPolynomial CompletedBase :=
  (inverseJPolynomialCompletionAlgebra N).toModule

local instance inverseJPowerSeriesModule : Module InverseJPolynomial TateCoefficients⟦X⟧ :=
  (tateReciprocalJPolynomialAlgebra N TateCoefficients).toModule

attribute [local instance] tateReciprocalJPolynomialAlgebra

private def arithmeticTatePolynomialMap :
    @RingHom InverseJPolynomial TateCoefficients⟦X⟧
      (inferInstance : CommRing InverseJPolynomial).toCommSemiring.toSemiring.toNonAssocSemiring
      inferInstance where
  toFun x := tateReciprocalJRingMap N TateCoefficients x
  map_one' := (tateReciprocalJRingMap N TateCoefficients).map_one
  map_mul' x y := (tateReciprocalJRingMap N TateCoefficients).map_mul x y
  map_zero' := (tateReciprocalJRingMap N TateCoefficients).map_zero
  map_add' x y := (tateReciprocalJRingMap N TateCoefficients).map_add x y

set_option backward.isDefEq.respectTransparency false in
private theorem infinityChartCompletionTateEquiv_comp :
    (infinityChartCompletionTateEquiv TateCoefficients).toRingHom.comp
      (algebraMap InverseJPolynomial CompletedBase) =
      arithmeticTatePolynomialMap N := by
  apply Polynomial.ringHom_ext'
  · apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
    exact Subsingleton.elim _ _
  · change infinityChartCompletionTateEquiv TateCoefficients
      (AdicCompletion.of BaseInverseJIdeal InverseJPolynomial Polynomial.X) =
      arithmeticTatePolynomialMap N Polynomial.X
    rw [infinityChartCompletionTateEquiv_coordinate]
    simp [arithmeticTatePolynomialMap, tateReciprocalJRingMap, tateReciprocalJCoordinate]
    exact (PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))).symm

/-- The Tate coordinate change is an equivalence over the actual polynomial infinity chart. -/
def infinityChartCompletionTateAlgEquiv : CompletedBase ≃ₐ[InverseJPolynomial] TateCoefficients⟦X⟧ where
  __ := infinityChartCompletionTateEquiv TateCoefficients
  commutes' a := RingHom.congr_fun (infinityChartCompletionTateEquiv_comp N) a

private theorem modularInfinityIdeal_eq : ExtendedInverseJIdeal = ChartInverseJIdeal := by
  change Ideal.map (algebraMap InverseJPolynomial InverseJChartRing) (Ideal.span ({Polynomial.X} : Set InverseJPolynomial)) = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private def modularInfinityCompletionEquiv : AdicCompletion ExtendedInverseJIdeal InverseJChartRing ≃ₐ[InverseJChartRing] AdicCompletion ChartInverseJIdeal InverseJChartRing :=
  AdicCompletion.congrₐ (AlgEquiv.refl : InverseJChartRing ≃ₐ[InverseJChartRing] InverseJChartRing) (by
    rw [← modularInfinityIdeal_eq N]
    exact Ideal.map_id ExtendedInverseJIdeal)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- At arithmetic coefficients the actual full formal canonical modular chart is the principal
completion of the actual finite infinity chart. The image of inverse j is a unit multiple of q. -/
theorem tateCanonicalFormalRing_equiv_arithmeticCompletion (hN : 4 ≤ N) :
    ∃ e : AdicCompletion ChartInverseJIdeal InverseJChartRing ≃+* TateCanonicalFormalRing N TateCoefficients,
      ∃ u : (TateCanonicalFormalRing N TateCoefficients)ˣ,
        e (AdicCompletion.of ChartInverseJIdeal InverseJChartRing (modularInfinityParameter N)) =
          tateCanonicalFormalParameter N TateCoefficients * (u : TateCanonicalFormalRing N TateCoefficients) := by
  have : Module.Finite InverseJPolynomial InverseJChartRing := modularInfinityChartRing_finite N hN
  obtain ⟨e, he⟩ := tateCanonicalFormalRing_equiv_infinityTensor N TateCoefficients hN
  let E₀ := infinityChartCompletionTateAlgEquiv N
  let E₁ := Algebra.TensorProduct.congr E₀
    (AlgEquiv.refl : InverseJChartRing ≃ₐ[InverseJPolynomial] InverseJChartRing)
  let E₂ := completionTensorAlgEquiv (B := InverseJChartRing) BaseInverseJIdeal
  let E₃ := modularInfinityCompletionEquiv N
  let E : AdicCompletion ChartInverseJIdeal InverseJChartRing ≃+* TateCanonicalFormalRing N TateCoefficients :=
    E₃.symm.toRingEquiv.trans (E₂.symm.toRingEquiv.trans (E₁.toRingEquiv.trans e.symm))
  obtain ⟨u, hu⟩ := (tateReciprocalJCoordinate TateCoefficients).exists_unit_toPowerSeries_eq_X_mul
  let f : TateCoefficients⟦X⟧ →+* (TateCoefficients⟦X⟧ ⊗[InverseJPolynomial] InverseJChartRing) := Algebra.TensorProduct.includeLeftRingHom
  let U := Units.map (e.symm.toRingHom.comp f).toMonoidHom u
  refine ⟨E, U, ?_⟩
  have h0 : E₃.symm (AdicCompletion.of ChartInverseJIdeal InverseJChartRing (modularInfinityParameter N)) =
      AdicCompletion.of ExtendedInverseJIdeal InverseJChartRing (modularInfinityParameter N) := by
    have h := AdicCompletion.congrₐ_of (AlgEquiv.refl : InverseJChartRing ≃ₐ[InverseJChartRing] InverseJChartRing)
      (show Ideal.map (AlgEquiv.refl : InverseJChartRing ≃ₐ[InverseJChartRing] InverseJChartRing) ExtendedInverseJIdeal = ChartInverseJIdeal from by
        rw [← modularInfinityIdeal_eq N]
        exact Ideal.map_id ExtendedInverseJIdeal) (modularInfinityParameter N)
    exact (AlgEquiv.symm_apply_eq E₃).mpr h.symm
  have h1 : E₂.symm (AdicCompletion.of ExtendedInverseJIdeal InverseJChartRing (modularInfinityParameter N)) =
      AdicCompletion.of BaseInverseJIdeal InverseJPolynomial Polynomial.X ⊗ₜ[InverseJPolynomial] (1 : InverseJChartRing) :=
    (AlgEquiv.symm_apply_eq E₂).mpr (completionTensorAlgEquiv_of_tmul_one BaseInverseJIdeal Polynomial.X).symm
  have h2 : E₀ (AdicCompletion.of BaseInverseJIdeal InverseJPolynomial Polynomial.X) =
      (tateReciprocalJCoordinate TateCoefficients).toPowerSeries :=
    infinityChartCompletionTateEquiv_coordinate TateCoefficients
  apply e.injective
  change e (e.symm (E₁ (E₂.symm (E₃.symm
    (AdicCompletion.of ChartInverseJIdeal InverseJChartRing (modularInfinityParameter N)))))) =
    e (tateCanonicalFormalParameter N TateCoefficients * (U : TateCanonicalFormalRing N TateCoefficients))
  rw [RingEquiv.apply_symm_apply, h0, h1]
  change Algebra.TensorProduct.congr E₀ (AlgEquiv.refl :
    InverseJChartRing ≃ₐ[InverseJPolynomial] InverseJChartRing)
    (AdicCompletion.of BaseInverseJIdeal InverseJPolynomial Polynomial.X ⊗ₜ[InverseJPolynomial]
      (1 : InverseJChartRing)) = _
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change E₀ (AdicCompletion.of BaseInverseJIdeal InverseJPolynomial Polynomial.X) ⊗ₜ[InverseJPolynomial]
    (1 : InverseJChartRing) = _
  rw [h2, hu, map_mul, he]
  change f (PowerSeries.X * (u : TateCoefficients⟦X⟧)) = f PowerSeries.X * e (e.symm (f (u : TateCoefficients⟦X⟧)))
  rw [map_mul, RingEquiv.apply_symm_apply]

#print axioms tateCanonicalFormalRing_equiv_arithmeticCompletion

end
end NajmanSupersingular.YOneModel
