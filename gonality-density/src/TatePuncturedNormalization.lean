import TameCuspAtThree
import TateKummerCuspGeometry
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.KummerSplit

/-!
# Normalization of Kummer-split punctured formal disks

For a regular coefficient ring, once a finite étale punctured-disk algebra splits under
a tame Kummer base change, its integral closure is a product of standard root charts.
After reduction, the product consists of power-series rings over the residue field,
with the parameter of the base acting by the corresponding powers.
-/

open PowerSeries
open scoped PowerSeries TensorProduct
open TauCeti

namespace NajmanSupersingular.YOneModel

variable (R : Type*) [CommRing R] [IsLocalRing R]

noncomputable local instance coefficientReductionAlgebra : Algebra R⟦X⟧ (CuspCoefficients R)⟦X⟧ :=
  (cuspCoefficientReduction R).toAlgebra

/-- Reducing a product of tame root charts gives a product of formal power-series disks.
The map from the base disk sends the parameter to the indicated power in each factor. -/
theorem tameRootProduct_specialFiber {C : Type*} [CommRing C] [Algebra R⟦X⟧ C]
    (h : IsFiniteProductOfStandardTameCovers R⟦X⟧ C (X : R⟦X⟧)) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, e i ≠ 0) ∧
      ∃ ψ : ((CuspCoefficients R)⟦X⟧ ⊗[R⟦X⟧] C) ≃+* (ι → (CuspCoefficients R)⟦X⟧),
        ∀ i, ψ (algebraMap (CuspCoefficients R)⟦X⟧
          ((CuspCoefficients R)⟦X⟧ ⊗[R⟦X⟧] C) X) i = X ^ e i := by
  let k := CuspCoefficients R
  have hX : algebraMap R⟦X⟧ k⟦X⟧ X = X := PowerSeries.map_X _
  have hp := h.baseChange k⟦X⟧
  rw [hX] at hp
  obtain ⟨ι, hi, e, he, _, ⟨φ⟩⟩ := hp
  let φ' := RingEquiv.piCongrRight (fun i ↦ tameCuspRootCoverEquiv k (Nat.ne_zero_of_lt (he i)))
  refine ⟨ι, hi, e, fun i ↦ Nat.ne_zero_of_lt (he i), φ.toRingEquiv.trans φ', fun i ↦ ?_⟩
  change tameCuspRootCoverEquiv k (Nat.ne_zero_of_lt (he i))
    (φ (algebraMap k⟦X⟧ (k⟦X⟧ ⊗[R⟦X⟧] C) X) i) = _
  rw [AlgEquiv.commutes]
  change tameCuspRootCoverHom k (Nat.ne_zero_of_lt (he i))
    (algebraMap k⟦X⟧ (standardTameCover k⟦X⟧ (X : k⟦X⟧) (e i)) X) = _
  rw [tameCuspRootCoverHom_algebraMap, PowerSeries.expand_X]

/-- A module-finite étale algebra on the punctured disk, split by the fraction field of a
Kummer root chart with invertible exponent, has integral closure a product of root charts.
Here `C` can be any chosen realization of that integral closure. -/
theorem puncturedTateIntegralClosure_of_kummerSplit [IsDomain R] [IsRegularRing R]
    (Sf : Type*) [CommRing Sf] [Algebra R⟦X⟧ Sf] [Algebra (Localization.Away (X : R⟦X⟧)) Sf]
    [IsScalarTower R⟦X⟧ (Localization.Away (X : R⟦X⟧)) Sf]
    [Algebra.Etale (Localization.Away (X : R⟦X⟧)) Sf]
    [Module.Finite (Localization.Away (X : R⟦X⟧)) Sf]
    (C : Type*) [CommRing C] [Algebra R⟦X⟧ C] [Algebra C Sf] [IsScalarTower R⟦X⟧ C Sf]
    [IsIntegralClosure C R⟦X⟧ Sf] {e : ℕ} (he : IsUnit (e : R))
    (K K' : Type*) [Field K] [Algebra R⟦X⟧ K] [Algebra (Localization.Away (X : R⟦X⟧)) K]
    [IsScalarTower R⟦X⟧ (Localization.Away (X : R⟦X⟧)) K] [IsFractionRing R⟦X⟧ K]
    [Field K'] [Algebra R⟦X⟧ K'] [Algebra (Localization.Away (X : R⟦X⟧)) K'] [Algebra K K']
    [IsScalarTower R⟦X⟧ K K'] [IsScalarTower (Localization.Away (X : R⟦X⟧)) K K']
    [Algebra (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [IsScalarTower R⟦X⟧ (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [IsFractionRing (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [Algebra.IsFiniteSplit K' (K' ⊗[Localization.Away (X : R⟦X⟧)] Sf)] :
    IsFiniteProductOfStandardTameCovers R⟦X⟧ C (X : R⟦X⟧) := by
  have hq : (X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ := mem_nonZeroDivisors_of_ne_zero X_ne_zero
  have hne : ¬ (X : R⟦X⟧) ∣ (e : R⟦X⟧) := by
    rintro ⟨g, hg⟩
    exact he.ne_zero (by simpa using congrArg (constantCoeff (R := R)) hg)
  have : IsRegularRing (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) :=
    IsRegularRing.of_ringEquiv (PowerSeries.quotientSpanXAlgEquiv R).symm.toRingEquiv
  exact isFiniteProductOfStandardTameCovers_of_isFiniteSplit_fractionRing hq (Localization.Away (X : R⟦X⟧)) Sf hne K K'

#print axioms tameRootProduct_specialFiber
#print axioms puncturedTateIntegralClosure_of_kummerSplit

end NajmanSupersingular.YOneModel
