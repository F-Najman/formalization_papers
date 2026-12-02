import TatePuncturedIsoNeighborhood
import TatePuncturedComparisonAtThree

/-! # The punctured Tate sign comparison at every prime-to-level base -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

/-- At every level at least four, the sign quotient of the actual exact-order marking scheme
is the canonical modular pullback over the punctured Tate disk. -/
theorem puncturedTateSignQuotient_comparison_iso (hN : 4 ≤ N) :
    IsIso (naiveLevelSignQuotientToModularPullback N (puncturedTateFamily N R) hN) := by
  let E := puncturedTateFamily N R
  let f := naiveLevelSignQuotientToModularPullback N E hN
  let g : pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E) ⟶ E.base :=
    pullback.snd _ _
  have : IsAffine E.base := inferInstanceAs (IsAffine (Spec (.of (PuncturedTateDisk R))))
  have : IsAffineHom g := inferInstance
  have : IsAffine (pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E)) :=
    isAffine_of_isAffineHom g
  have : IsFinite f := puncturedTateSignQuotient_comparison_finite N R hN
  have : LocallyOfFinitePresentation f :=
    puncturedTateSignQuotient_comparison_finitePresentation N R hN
  refine isIso_of_finite_of_locallyOfFinitePresentation_of_all_local_tests f ?_
  intro A _ _ a
  refine isIso_pullback_of_strictHenselianLocalIso f ?_ a
  intro B _ _ b
  exact finite_isIso_pullback_of_strictHenselian_test f
    (fun C _ _ ↦ puncturedTateSignQuotient_comparison_bijective N R hN (A := C)) b

/-- The punctured sign comparison holds for every prime-to-level coefficient ring. -/
theorem hasPuncturedSignComparison : HasPuncturedSignComparison N :=
  fun S _ _ hN ↦ puncturedTateSignQuotient_comparison_iso N S hN

#print axioms puncturedTateSignQuotient_comparison_iso
#print axioms hasPuncturedSignComparison

end
end NajmanSupersingular.YOneModel
