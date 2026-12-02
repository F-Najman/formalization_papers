import TatePuncturedIsoNeighborhood
import TatePuncturedNormalization

/-!
# The integral closure of the actual punctured modular algebra
-/

open AlgebraicGeometry CategoryTheory Limits PowerSeries
open TauCeti TauCeti.AlgebraicGeometry
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

/-- The pullback of the open modular curve over the punctured disk of the Tate family. -/
abbrev puncturedTateModularScheme :=
  pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N (puncturedTateFamily N R))

/-- The structure of the actual punctured modular pullback over the punctured Tate disk. -/
abbrev puncturedTateModularStructure :
    puncturedTateModularScheme N R ⟶ Spec (.of (PuncturedTateDisk R)) :=
  pullback.snd _ _

/-- The coordinate ring of the actual punctured modular scheme. -/
abbrev PuncturedTateModularRing :=
  Γ(puncturedTateModularScheme N R, ⊤)

private abbrev puncturedTateModularRingMap :
    PuncturedTateDisk R →+* PuncturedTateModularRing N R :=
  ((Scheme.ΓSpecIso (.of (PuncturedTateDisk R))).inv ≫
    (puncturedTateModularStructure N R).appTop).hom

instance puncturedTateModularAlgebra : Algebra (PuncturedTateDisk R) (PuncturedTateModularRing N R) :=
  (puncturedTateModularRingMap N R).toAlgebra

instance puncturedTateModularPowerSeriesAlgebra :
    Algebra R⟦X⟧ (PuncturedTateModularRing N R) :=
  ((puncturedTateModularRingMap N R).comp (algebraMap R⟦X⟧ (PuncturedTateDisk R))).toAlgebra

instance puncturedTateModularIsScalarTower :
    IsScalarTower R⟦X⟧ (PuncturedTateDisk R) (PuncturedTateModularRing N R) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The coordinate ring of the actual modular pullback is finite étale over the
punctured Tate disk under the punctured sign comparison. -/
theorem puncturedTateModularAlgebra_finite_etale_of_signComparison (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) :
    Module.Finite (PuncturedTateDisk R) (PuncturedTateModularRing N R) ∧
      Algebra.Etale (PuncturedTateDisk R) (PuncturedTateModularRing N R) := by
  let f := puncturedTateModularStructure N R
  have ⟨_, _⟩ := puncturedTateModularPullback_finite_etale_of_signComparison N R hN hSign
  have : IsFinite f := ‹IsFinite (pullback.snd _ _)›
  have : Etale f := ‹Etale (pullback.snd _ _)›
  have : IsAffine (puncturedTateModularScheme N R) := isAffine_of_isAffineHom f
  refine ⟨f.moduleFinite_appTop rfl, RingHom.Etale.toAlgebra ?_⟩
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (HasRingHomProperty.appTop @Etale f inferInstance)

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularAlgebra_finite_etale (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    Module.Finite (PuncturedTateDisk R) (PuncturedTateModularRing N R) ∧
      Algebra.Etale (PuncturedTateDisk R) (PuncturedTateModularRing N R) :=
  puncturedTateModularAlgebra_finite_etale_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

/-- If the actual modular algebra splits over a Kummer fraction field, its integral
closure over the formal disk has standard tame power-series charts. -/
theorem puncturedTateModularIntegralClosure_of_kummerSplit_of_signComparison [IsLocalRing R] [IsDomain R]
    [IsRegularRing R] (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) {e : ℕ} (he : IsUnit (e : R))
    (K K' : Type) [Field K] [Algebra R⟦X⟧ K] [Algebra (PuncturedTateDisk R) K]
    [IsScalarTower R⟦X⟧ (PuncturedTateDisk R) K] [IsFractionRing R⟦X⟧ K]
    [Field K'] [Algebra R⟦X⟧ K'] [Algebra (PuncturedTateDisk R) K'] [Algebra K K']
    [IsScalarTower R⟦X⟧ K K'] [IsScalarTower (PuncturedTateDisk R) K K']
    [Algebra (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [IsScalarTower R⟦X⟧ (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [IsFractionRing (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [Algebra.IsFiniteSplit K' (K' ⊗[PuncturedTateDisk R] PuncturedTateModularRing N R)] :
    IsFiniteProductOfStandardTameCovers R⟦X⟧
      (integralClosure R⟦X⟧ (PuncturedTateModularRing N R)) (X : R⟦X⟧) := by
  have ⟨_, _⟩ := puncturedTateModularAlgebra_finite_etale_of_signComparison N R hN hSign
  exact puncturedTateIntegralClosure_of_kummerSplit R (PuncturedTateModularRing N R)
    (integralClosure R⟦X⟧ (PuncturedTateModularRing N R)) he K K'

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularIntegralClosure_of_kummerSplit [IsLocalRing R] [IsDomain R]
    [IsRegularRing R] (hN : 4 ≤ N) (hEven : 2 ∣ N) {e : ℕ} (he : IsUnit (e : R))
    (K K' : Type) [Field K] [Algebra R⟦X⟧ K] [Algebra (PuncturedTateDisk R) K]
    [IsScalarTower R⟦X⟧ (PuncturedTateDisk R) K] [IsFractionRing R⟦X⟧ K]
    [Field K'] [Algebra R⟦X⟧ K'] [Algebra (PuncturedTateDisk R) K'] [Algebra K K']
    [IsScalarTower R⟦X⟧ K K'] [IsScalarTower (PuncturedTateDisk R) K K']
    [Algebra (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [IsScalarTower R⟦X⟧ (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [IsFractionRing (standardTameCover R⟦X⟧ (X : R⟦X⟧) e) K']
    [Algebra.IsFiniteSplit K' (K' ⊗[PuncturedTateDisk R] PuncturedTateModularRing N R)] :
    IsFiniteProductOfStandardTameCovers R⟦X⟧
      (integralClosure R⟦X⟧ (PuncturedTateModularRing N R)) (X : R⟦X⟧) :=
  puncturedTateModularIntegralClosure_of_kummerSplit_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)
    he K K'

#print axioms puncturedTateModularAlgebra_finite_etale
#print axioms puncturedTateModularAlgebra_finite_etale_of_signComparison
#print axioms puncturedTateModularIntegralClosure_of_kummerSplit
#print axioms puncturedTateModularIntegralClosure_of_kummerSplit_of_signComparison

end
end NajmanSupersingular.YOneModel
