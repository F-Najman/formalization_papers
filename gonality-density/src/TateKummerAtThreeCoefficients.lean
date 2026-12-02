import TateKummerNormalizedCharts
import TateCanonicalLocalizedIntegralClosure
import TateCanonicalKummerCharts
import TauCeti.RingTheory.Smooth.Regular

/-!
# The punctured modular algebra over the cyclotomic local rings at three
-/

open TauCeti Polynomial
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "Coeff" => PrimeToLevelRing N
local notation "Cyclo" => cyclotomicTateCoefficients N

omit [NeZero N] in
private theorem primeToLevel_level_unit : IsUnit (N : Coeff) := by
  simpa only [map_natCast] using
    IsLocalization.Away.algebraMap_isUnit (S := Coeff) (N : ℤ)

omit [NeZero N] in
private theorem tateCyclotomicCoefficients_isRegularRing : IsRegularRing Cyclo := by
  have : IsRegularRing Coeff := IsRegularRing.of_isLocalization
    (R := ℤ) (Submonoid.powers (N : ℤ)) Coeff
  have : Algebra.Etale Coeff Cyclo :=
    Polynomial.etale_adjoinRoot_cyclotomic (primeToLevel_level_unit N)
  exact IsRegularRing.of_smooth (R := Coeff)

/-- There is a cyclotomic coefficient prime of residue characteristic three whenever
three is prime to the level. -/
theorem exists_cyclotomicTateCoefficientPrime_above_three
    (hN : (N : ZMod 3) ≠ 0) : ∃ p : Ideal Cyclo, p.IsPrime ∧ (3 : Cyclo) ∈ p := by
  let K := AlgebraicClosure (ZMod 3)
  have h : (N : K) ≠ 0 := by
    simpa only [map_natCast, map_zero] using
      (RingHom.injective (algebraMap (ZMod 3) K)).ne hN
  let g : Coeff →+* K := IsLocalization.Away.lift (N : ℤ)
    (g := Int.castRingHom K) (by simpa only [map_natCast] using isUnit_iff_ne_zero.mpr h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (cyclotomic N K)
    (degree_cyclotomic_pos N K (NeZero.pos N)).ne'
  have hx' : (cyclotomic N Coeff).eval₂ g x = 0 := by
    rw [← Polynomial.eval_map, map_cyclotomic]
    exact hx
  let f : Cyclo →+* K := AdjoinRoot.lift g x hx'
  refine ⟨RingHom.ker f, RingHom.ker_isPrime f, RingHom.mem_ker.mpr ?_⟩
  rw [map_ofNat]
  exact (show ((3 : ℕ) : K) = 0 by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap (ZMod 3) K)
      (ZMod.natCast_self 3))

variable (p : Ideal (cyclotomicTateCoefficients N)) [p.IsPrime]

local notation "Rₚ" => Localization.AtPrime p

local instance tateCyclotomicLocalCoefficientAlgebra : Algebra Coeff Rₚ :=
  ((algebraMap Cyclo Rₚ).comp (algebraMap Coeff Cyclo)).toAlgebra

private theorem tateCyclotomicLocalRoot :
    ∃ ζ : Rₚˣ, (cyclotomic N Rₚ).IsRoot (ζ : Rₚ) := by
  let I := cyclotomic N Coeff
  have hr₀ : (cyclotomic N Cyclo).IsRoot (AdjoinRoot.root I) := by
    rw [← map_cyclotomic N (algebraMap Coeff Cyclo), IsRoot, eval_map_algebraMap]
    exact AdjoinRoot.aeval_algHom_eq_zero I (AlgHom.id Coeff Cyclo)
  let loc : Cyclo →+* Rₚ := algebraMap Cyclo Rₚ
  have hr : (cyclotomic N Rₚ).IsRoot (loc (AdjoinRoot.root I)) := by
    rw [← map_cyclotomic N loc]
    exact hr₀.map loc
  have hN : IsUnit (N : Rₚ) := by
    simpa only [map_natCast] using (primeToLevel_level_unit N).map (algebraMap Coeff Rₚ)
  have h := ((isRoot_cyclotomic_iff_forall_isPrimitiveRoot hN).mp hr).1
  refine ⟨(rootsOfUnity.mkOfPowEq (loc (AdjoinRoot.root I)) h : Rₚˣ), ?_⟩
  simpa only [rootsOfUnity.coe_mkOfPowEq] using hr

/-- Over every cyclotomic localization at a prime above three, adjoining the Kummer
period root splits the actual punctured modular algebra. -/
theorem puncturedTateModularAlgebra_cyclotomicLocalization_isFiniteSplit
    (hN : 4 ≤ N) (hEven : 2 ∣ N) (hp : (3 : Cyclo) ∈ p) :
    let _ : IsRegularRing Cyclo := tateCyclotomicCoefficients_isRegularRing N
    let _ : IsRegularRing Rₚ := inferInstance
    let _ : IsRegularLocalRing Rₚ := inferInstance
    let _ : IsDomain Rₚ := inferInstance
    let _ := (tateKummerPuncturedFractionRingHom Rₚ N (NeZero.ne N)).toAlgebra
    IsLocalRing.residue Rₚ 3 = 0 ∧
      Algebra.IsFiniteSplit (FractionRing Rₚ⟦X⟧)
        (FractionRing Rₚ⟦X⟧ ⊗[PuncturedTateDisk Rₚ] PuncturedTateModularRing N Rₚ) := by
  let _ : IsRegularRing Cyclo := tateCyclotomicCoefficients_isRegularRing N
  let _ : IsRegularRing Rₚ := inferInstance
  let _ : IsRegularLocalRing Rₚ := inferInstance
  let _ : IsDomain Rₚ := inferInstance
  let _ := (tateKummerPuncturedFractionRingHom Rₚ N (NeZero.ne N)).toAlgebra
  constructor
  · apply (IsLocalRing.residue_eq_zero_iff _).2
    rw [← map_ofNat (algebraMap Cyclo Rₚ) 3]
    change (3 : Cyclo) ∈ (IsLocalRing.maximalIdeal Rₚ).under Cyclo
    rwa [Localization.AtPrime.under_maximalIdeal]
  · obtain ⟨ζ, hζ⟩ := tateCyclotomicLocalRoot N p
    exact puncturedTateModularAlgebra_isFiniteSplit_kummerFraction N Rₚ hN hEven
      (algebraMap Rₚ (FractionRing Rₚ)) (IsFractionRing.injective Rₚ (FractionRing Rₚ)) ζ hζ

/-- At any prime of the arithmetic cyclotomic coefficient ring above three, the normalization
of the actual punctured modular algebra has the standard tame cusp charts. -/
theorem puncturedTateModularIntegralClosure_cyclotomicLocalization_has_tameCharts
    (hN : 4 ≤ N) (hEven : 2 ∣ N) (hp : (3 : Cyclo) ∈ p) :
    IsLocalRing.residue Rₚ 3 = 0 ∧
      IsFiniteProductOfStandardTameCovers Rₚ⟦X⟧
        (integralClosure Rₚ⟦X⟧ (PuncturedTateModularRing N Rₚ)) (PowerSeries.X : Rₚ⟦X⟧) := by
  have : IsRegularRing Cyclo := tateCyclotomicCoefficients_isRegularRing N
  have : IsRegularRing Rₚ := inferInstance
  have : IsRegularLocalRing Rₚ := inferInstance
  have : IsDomain Rₚ := inferInstance
  constructor
  · apply (IsLocalRing.residue_eq_zero_iff _).2
    rw [← map_ofNat (algebraMap Cyclo Rₚ) 3]
    change (3 : Cyclo) ∈ (IsLocalRing.maximalIdeal Rₚ).under Cyclo
    rwa [Localization.AtPrime.under_maximalIdeal]
  · obtain ⟨ζ, hζ⟩ := tateCyclotomicLocalRoot N p
    exact puncturedTateModularIntegralClosure_has_tameCharts N Rₚ hN hEven ζ hζ

/-- The actual full canonical model has tame power-series cusp charts over each
cyclotomic coefficient localization under the punctured sign comparison. -/
theorem tateCanonicalFormalRing_cyclotomicLocalization_has_tameCharts_of_signComparison
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) :
    let _ := tateCanonicalFormalBaseAlgebra N Rₚ
    IsFiniteProductOfStandardTameCovers Rₚ⟦X⟧
      (TateCanonicalFormalRing N Rₚ) (PowerSeries.X : Rₚ⟦X⟧) := by
  have : IsRegularRing Cyclo := tateCyclotomicCoefficients_isRegularRing N
  have : IsRegularRing Rₚ := inferInstance
  have : IsRegularLocalRing Rₚ := inferInstance
  have : IsDomain Rₚ := inferInstance
  have : Algebra.Etale Coeff Cyclo :=
    Polynomial.etale_adjoinRoot_cyclotomic (primeToLevel_level_unit N)
  have h₁ : RingHom.Flat (algebraMap Coeff Cyclo) :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have h₂ : RingHom.Flat (algebraMap Cyclo Rₚ) :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Rₚ p.primeCompl)
  let : Module Coeff Rₚ := (inferInstance : Algebra Coeff Rₚ).toModule
  have : Module.Flat Coeff Rₚ := RingHom.flat_algebraMap_iff.mp (h₁.comp h₂)
  obtain ⟨ζ, hζ⟩ := tateCyclotomicLocalRoot N p
  exact tateCanonicalFormalRing_has_tameCharts_of_integralClosure_of_signComparison N Rₚ hN hSign ζ hζ
    (tateCanonicalFormalRing_isIntegralClosure_cyclotomicLocalization N p.primeCompl hN)

/-- The even-level form of the punctured sign comparison result. -/
theorem tateCanonicalFormalRing_cyclotomicLocalization_has_tameCharts
    (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    let _ := tateCanonicalFormalBaseAlgebra N Rₚ
    IsFiniteProductOfStandardTameCovers Rₚ⟦X⟧
      (TateCanonicalFormalRing N Rₚ) (PowerSeries.X : Rₚ⟦X⟧) :=
  tateCanonicalFormalRing_cyclotomicLocalization_has_tameCharts_of_signComparison N p hN (hasPuncturedSignComparison_of_even_level N hEven)

private abbrev localResidueCoeff := IsLocalRing.ResidueField Rₚ

local instance localResidueCoeff_algebra : Algebra Coeff (localResidueCoeff N p) :=
  ((IsLocalRing.residue Rₚ).comp (algebraMap Coeff Rₚ)).toAlgebra

/-- Reducing the actual full canonical cusp algebra to the cyclotomic residue field
gives a product of the corresponding tame charts of the special fibre. -/
theorem tateCanonicalFormalRing_cyclotomicResidue_has_tameCharts
    (hN : 4 ≤ N) (hEven : 2 ∣ N) (hp : (3 : Cyclo) ∈ p) :
    let k := localResidueCoeff N p
    let _ := tateCanonicalFormalBaseAlgebra N k
    (3 : k) = 0 ∧ IsFiniteProductOfStandardTameCovers k⟦X⟧
      (TateCanonicalFormalRing N k) (PowerSeries.X : k⟦X⟧) := by
  let k := localResidueCoeff N p
  let _ : Algebra k⟦X⟧ (TateCanonicalFormalRing N k) := tateCanonicalFormalBaseAlgebra N k
  let _ : Algebra Rₚ⟦X⟧ k⟦X⟧ := tateCoefficientPowerSeriesAlgebra Rₚ k
  let _ : Algebra Rₚ⟦X⟧ (TateCanonicalFormalRing N Rₚ) := tateCanonicalFormalBaseAlgebra N Rₚ
  let : SMul Coeff k := (inferInstance : Algebra Coeff k).toSMul
  let : SMul Coeff Rₚ := (inferInstance : Algebra Coeff Rₚ).toSMul
  let : SMul Rₚ k := (inferInstance : Algebra Rₚ k).toSMul
  have hTower : IsScalarTower Coeff Rₚ k := IsScalarTower.of_algebraMap_eq' rfl
  constructor
  · change IsLocalRing.residue Rₚ 3 = 0
    exact (puncturedTateModularIntegralClosure_cyclotomicLocalization_has_tameCharts N p hN hEven hp).1
  · obtain ⟨e⟩ := tateCanonicalFormalRing_equiv_coefficientTensor N Rₚ k hN
    have h := (tateCanonicalFormalRing_cyclotomicLocalization_has_tameCharts N p hN hEven).baseChange k⟦X⟧
    change IsFiniteProductOfStandardTameCovers k⟦X⟧ _ (PowerSeries.map (algebraMap Rₚ k) PowerSeries.X) at h
    rw [PowerSeries.map_X] at h
    exact h.of_algEquiv e.symm

#print axioms exists_cyclotomicTateCoefficientPrime_above_three
#print axioms puncturedTateModularAlgebra_cyclotomicLocalization_isFiniteSplit
#print axioms puncturedTateModularIntegralClosure_cyclotomicLocalization_has_tameCharts
#print axioms tateCanonicalFormalRing_cyclotomicLocalization_has_tameCharts
#print axioms tateCanonicalFormalRing_cyclotomicLocalization_has_tameCharts_of_signComparison
#print axioms tateCanonicalFormalRing_cyclotomicResidue_has_tameCharts

end
end NajmanSupersingular.YOneModel
