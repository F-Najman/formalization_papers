import DensityModularTheorem15ArithmeticNonDensity
import DensityMordellLangDyadicCoordinateVojta

/-! # Theorem 1.5 from a dyadic one-coordinate bound on actual projective models -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "q" n => densityModularThreeGenericStructure n

/-- A dyadic projective one-coordinate height bound gives the density bound in
characteristic three at every level of the tower. -/
theorem densityModularThreeGeneric_densityBound_of_dyadicOneCoordinateHeightBounds (n : ℕ)
    (hV : NumberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds ℚ (AlgebraicClosure ℚ)) :
    SporadicLifts.DensityBound (q n) (684 * (3 * 4 ^ n)) 96 :=
  densityModularThreeGeneric_densityBound_of_arithmeticNonDensity n
    (mordellLangFiniteStabilizerNonDensity_of_dyadicOneCoordinateHeightBounds hV)

/-- A dyadic projective one-coordinate height bound supplies the arithmetic input
to the canonical rational sporadicity theorem. -/
theorem theorem15_sporadic_of_dyadicOneCoordinateHeightBounds
    (hV : NumberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds ℚ (AlgebraicClosure ℚ)) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (q n) x ∧
          (q n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_of_arithmeticNonDensity
    (mordellLangFiniteStabilizerNonDensity_of_dyadicOneCoordinateHeightBounds hV)

#print axioms densityModularThreeGeneric_densityBound_of_dyadicOneCoordinateHeightBounds
#print axioms theorem15_sporadic_of_dyadicOneCoordinateHeightBounds

end
end NajmanSupersingular.YOneModel
