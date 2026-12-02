import TateLocalizedPowerSeriesCompletion
import TateFiniteAlgebraCompletion
import TateCoefficientPowerSeries
import TatePrincipalCompletionClosure
import TauCeti.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localizing coefficients and completing a finite algebra on the Tate disk
-/

open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable {B : Type} [CommRing B] (M : Submonoid B)
variable (C : Type) [CommRing C] [Algebra B⟦X⟧ C]

local notation "Base" => B⟦X⟧
local notation "D" => localizedTateDisc M
local notation "TateLoc" => (Localization M)⟦X⟧
local notation "FinLoc" => D ⊗[Base] C
local notation "I" => localizedTateDiscIdeal M
local notation "t" => localizedTateDiscParameter M
local notation "q'" => algebraMap D FinLoc t

local instance : Algebra D TateLoc := (localizedTateDiscToPowerSeries M).toAlgebra
local instance : Algebra Base TateLoc := tateCoefficientPowerSeriesAlgebra B (Localization M)
local instance : SMul Base D := (inferInstance : Algebra Base D).toSMul

local instance : IsScalarTower Base D TateLoc := IsScalarTower.of_algebraMap_eq fun x ↦
  (localizedTateDiscToPowerSeries_algebraMap M x).symm

set_option maxHeartbeats 800000 in
/-- Localize the finite algebra by the coefficient denominators and complete along the Tate
parameter. The result is its base change to the formal disk over the localized coefficients. -/
theorem localizedFiniteTateAlgebra_completion_equiv [IsNoetherianRing B] [Module.Finite Base C] :
    ∃ e : AdicCompletion (Ideal.span {q'}) FinLoc ≃+* TateLoc ⊗[Base] C,
      e (AdicCompletion.of (Ideal.span {q'}) FinLoc q') =
        Algebra.TensorProduct.includeLeftRingHom (PowerSeries.X : TateLoc) := by
  obtain ⟨d, hd⟩ := localizedTateDisc_completion_equiv M
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing
    (M.map (PowerSeries.C : B →+* Base)) D inferInstance
  have : Module.Finite D FinLoc := inferInstance
  have hj : (I).map (algebraMap D FinLoc) = Ideal.span {q'} := by
    rw [show I = Ideal.span {t} from rfl, Ideal.map_span, Set.image_singleton]
  let e₀ : AdicCompletion ((I).map (algebraMap D FinLoc)) FinLoc ≃ₐ[FinLoc]
      AdicCompletion (Ideal.span {q'}) FinLoc :=
    AdicCompletion.congrₐ (AlgEquiv.refl : FinLoc ≃ₐ[FinLoc] FinLoc) (by
      rw [← hj]
      exact Ideal.map_id _)
  let e₁ := completionTensorAlgEquiv (B := FinLoc) I
  let dA : AdicCompletion I D ≃ₐ[D] TateLoc :=
    { d with commutes' := hd }
  let e₂ := Algebra.TensorProduct.congr dA (AlgEquiv.refl : FinLoc ≃ₐ[D] FinLoc)
  let e₃ := Algebra.TensorProduct.cancelBaseChange Base D TateLoc TateLoc C
  refine ⟨e₀.symm.toRingEquiv.trans (e₁.symm.toRingEquiv.trans (e₂.toRingEquiv.trans e₃.toRingEquiv)), ?_⟩
  have he₀ : e₀.symm (AdicCompletion.of (Ideal.span {q'}) FinLoc q') =
      AdicCompletion.of ((I).map (algebraMap D FinLoc)) FinLoc q' := by
    apply (AlgEquiv.symm_apply_eq e₀).mpr
    exact (AdicCompletion.congrₐ_of (AlgEquiv.refl : FinLoc ≃ₐ[FinLoc] FinLoc) (by
      rw [← hj]
      exact Ideal.map_id _) q').symm
  have he₁ : e₁.symm (AdicCompletion.of ((I).map (algebraMap D FinLoc)) FinLoc q') =
      AdicCompletion.of I D t ⊗ₜ[D] (1 : FinLoc) :=
    (AlgEquiv.symm_apply_eq e₁).mpr (completionTensorAlgEquiv_of_tmul_one I t).symm
  change e₃ (e₂ (e₁.symm (e₀.symm (AdicCompletion.of (Ideal.span {q'}) FinLoc q')))) = _
  rw [he₀, he₁, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change e₃ ((d (AdicCompletion.of I D t)) ⊗ₜ[D] (1 : FinLoc)) = _
  rw [hd, localizedTateDiscToPowerSeries_algebraMap, PowerSeries.map_X]
  change e₃ (PowerSeries.X ⊗ₜ[D] ((1 : D) ⊗ₜ[Base] (1 : C))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  rfl

/-- Coefficient localization preserves integral closure inside the punctured finite algebra. -/
theorem localizedFiniteTateAlgebra_isIntegrallyClosedIn_away
    [IsIntegrallyClosedIn C (Localization.Away (algebraMap Base C PowerSeries.X))] :
    IsIntegrallyClosedIn FinLoc (Localization.Away q') := by
  let q := algebraMap Base C PowerSeries.X
  let Q := Localization.Away q
  let M₀ := M.map (PowerSeries.C : B →+* Base)
  let M₁ := Algebra.algebraMapSubmonoid C M₀
  let _ : Algebra C FinLoc := Algebra.TensorProduct.rightAlgebra
  have hm : IsLocalization M₁ FinLoc := IsLocalization.tensorRight (S := C) (A := D) M₀
  have hq : algebraMap C FinLoc q = q' := by
    change ((1 : D) ⊗ₜ[Base] algebraMap Base C PowerSeries.X) =
      algebraMap Base D PowerSeries.X ⊗ₜ[Base] (1 : C)
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul _).symm
  let V := Q ⊗[C] FinLoc
  let _ : Algebra FinLoc V := Algebra.TensorProduct.rightAlgebra
  have hLoc : IsLocalization (Algebra.algebraMapSubmonoid Q M₁) V :=
    IsLocalization.tensor (S := Q) (A := FinLoc) M₁
  have hv := TauCeti.IsLocalization.isIntegrallyClosedIn
    (R := C) (S := Q) (Rf := FinLoc) (Sf := V) M₁
  have : IsLocalization.Away q' V := by
    rw [← hq]
    exact IsLocalization.Away.tensorRight (S := FinLoc) q Q
  let e : V ≃ₐ[FinLoc] Localization.Away q' :=
    IsLocalization.algEquiv (Submonoid.powers q') V _
  exact e.isIntegrallyClosedIn.mp hv

/-- The principal completion of the coefficient-localized finite algebra is integrally
closed in its puncture whenever the original finite algebra has that property. -/
theorem localizedFiniteTateAlgebra_completion_isIntegrallyClosedIn_away
    [IsNoetherianRing B] [Module.Finite Base C]
    [IsIntegrallyClosedIn C (Localization.Away (algebraMap Base C PowerSeries.X))] :
    let U := AdicCompletion (Ideal.span {q'}) FinLoc
    IsIntegrallyClosedIn U (Localization.Away (algebraMap FinLoc U q')) := by
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing
    (M.map (PowerSeries.C : B →+* Base)) D inferInstance
  have : Module.Finite D FinLoc := inferInstance
  have : IsNoetherianRing FinLoc := IsNoetherianRing.of_finite D FinLoc
  have hc := localizedFiniteTateAlgebra_isIntegrallyClosedIn_away M C
  have hq : q' ∈ nonZeroDivisors FinLoc := isRegular_iff_mem_nonZeroDivisors.mp <|
    (IsLocalization.injective_iff_isRegular (S := Localization.Away q') (Submonoid.powers q')).mp
      (isIntegrallyClosedIn_iff.mp hc).1 ⟨q', 1, pow_one _⟩
  exact isIntegrallyClosedIn_principalCompletion_away q' hq

#print axioms localizedFiniteTateAlgebra_completion_equiv
#print axioms localizedFiniteTateAlgebra_isIntegrallyClosedIn_away
#print axioms localizedFiniteTateAlgebra_completion_isIntegrallyClosedIn_away

end
end NajmanSupersingular.YOneModel
