import TatePuncturedKummerSplit
import Mathlib.Algebra.Field.ULift

/-!
# Tame charts for the integral closure of the actual punctured modular algebra
-/

open TauCeti Polynomial PowerSeries
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [IsDomain R] [Algebra (PrimeToLevelRing N) R]

local notation "A" => R⟦X⟧
local notation "D" => PuncturedTateDisk R
local notation "K" => FractionRing R⟦X⟧
local notation "B" => standardTameCover A (PowerSeries.X : A) N

omit [NeZero N] [IsDomain R] in
private theorem levelUnit' : IsUnit (N : R) := by
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ)
  simpa only [map_natCast] using h.map (algebraMap (PrimeToLevelRing N) R)

set_option backward.isDefEq.respectTransparency false in
/-- The normalization in the actual punctured modular algebra has tame root charts once the
regular local coefficient ring contains a primitive level root. The Kummer splitting is
supplied by the rational Tate torsion theorem, with no separate splitting hypothesis. -/
theorem puncturedTateModularIntegralClosure_has_tameCharts_of_signComparison
    [IsLocalRing R] [IsRegularRing R] (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    IsFiniteProductOfStandardTameCovers A
      (integralClosure A (PuncturedTateModularRing N R)) (PowerSeries.X : A) := by
  let e := tameCuspRootCoverEquiv R (NeZero.ne N)
  let K₀ := ULift.{0} K
  let a : A →+* K := algebraMap A K
  let a₀ : A →+* K₀ := ULift.ringEquiv.symm.toRingHom.comp a
  let d := tateKummerPuncturedFractionRingHom R N (NeZero.ne N)
  let b : B →+* K := a.comp e.toRingHom
  let : Algebra B K := b.toAlgebra
  have hB : IsFractionRing B K := (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := K) e.symm).mp inferInstance
  let : Algebra A K₀ := a₀.toAlgebra
  let e₀ : K ≃ₐ[A] K₀ :=
    { ULift.ringEquiv.symm with commutes' _ := rfl }
  have hK₀ : IsFractionRing A K₀ := IsFractionRing.of_algEquiv e₀
  have hq : (PowerSeries.X : A) ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_iff_ne_zero.mpr PowerSeries.X_ne_zero
  let : Algebra D K₀ :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (.powers (PowerSeries.X : A))
      (nonZeroDivisors A) (Submonoid.powers_le.mpr hq)
  let : SMul A D := (inferInstance : Algebra A D).toSMul
  let : SMul A K₀ := (inferInstance : Algebra A K₀).toSMul
  let : SMul D K₀ := (inferInstance : Algebra D K₀).toSMul
  have hTower₀ : IsScalarTower A D K₀ :=
    IsLocalization.localization_isScalarTower_of_submonoid_le D K₀ (.powers (PowerSeries.X : A))
      (nonZeroDivisors A) (Submonoid.powers_le.mpr hq)
  let qToT : A →+* A := (PowerSeries.expand N (NeZero.ne N)).toRingHom
  have hExpand : Function.Injective qToT := by
    intro x y hxy
    apply PowerSeries.ext
    intro i
    have hi := congrArg (PowerSeries.coeff (R := R) (N * i)) hxy
    change PowerSeries.coeff (N * i) (PowerSeries.expand N (NeZero.ne N) x) =
      PowerSeries.coeff (N * i) (PowerSeries.expand N (NeZero.ne N) y) at hi
    simpa only [PowerSeries.coeff_expand_mul] using hi
  let aK : A →+* K := a.comp qToT
  have hAK : Function.Injective aK := (IsFractionRing.injective A K).comp hExpand
  let inc : K₀ →+* K :=
    IsLocalization.lift (M := nonZeroDivisors A) (g := aK)
      (IsFractionRing.isUnit_map_of_injective hAK)
  have hInc (x : A) : inc (algebraMap A K₀ x) = aK x := IsLocalization.lift_eq _ _
  have hd (x : A) : d (algebraMap A D x) = aK x :=
    IsLocalization.Away.lift_eq (PowerSeries.X : A) _ _
  let : Algebra A K := aK.toAlgebra
  let : Algebra D K := d.toAlgebra
  let : Algebra K₀ K := inc.toAlgebra
  let : SMul A K := (inferInstance : Algebra A K).toSMul
  let : SMul D K := (inferInstance : Algebra D K).toSMul
  let : SMul K₀ K := (inferInstance : Algebra K₀ K).toSMul
  let : SMul A B := (inferInstance : Algebra A B).toSMul
  let : SMul B K := (inferInstance : Algebra B K).toSMul
  have hA : IsScalarTower A K₀ K := IsScalarTower.of_algebraMap_eq fun x ↦
    (hInc x).symm
  have hD : IsScalarTower D K₀ K := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : A))
    apply RingHom.ext
    intro x
    change d (algebraMap A D x) = inc (algebraMap D K₀ (algebraMap A D x))
    rw [hd, ← IsScalarTower.algebraMap_apply A D K₀]
    exact (hInc x).symm
  have hAB : IsScalarTower A B K := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change a (qToT x) = a (e (algebraMap A B x))
    congr 1
    exact (tameCuspRootCoverHom_algebraMap R (NeZero.ne N) x).symm
  have : Algebra.IsFiniteSplit K (K ⊗[D] PuncturedTateModularRing N R) :=
    puncturedTateModularAlgebra_isFiniteSplit_kummerFraction_of_signComparison N R hN hSign
      (algebraMap R (FractionRing R)) (IsFractionRing.injective R (FractionRing R)) ζ hζ
  exact puncturedTateModularIntegralClosure_of_kummerSplit_of_signComparison N R hN hSign
    (levelUnit' N R) K₀ K

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularIntegralClosure_has_tameCharts
    [IsLocalRing R] [IsRegularRing R] (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    IsFiniteProductOfStandardTameCovers A
      (integralClosure A (PuncturedTateModularRing N R)) (PowerSeries.X : A) :=
  puncturedTateModularIntegralClosure_has_tameCharts_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)
    ζ hζ

#print axioms puncturedTateModularIntegralClosure_has_tameCharts
#print axioms puncturedTateModularIntegralClosure_has_tameCharts_of_signComparison

end
end NajmanSupersingular.YOneModel
