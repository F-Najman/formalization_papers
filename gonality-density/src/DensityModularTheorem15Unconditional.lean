import DensityMordellLangArithmeticPointedHeight
import DensityModularTheorem15DyadicCoordinateVojta

/-! # Theorem 1.5 of the gonality and density paper -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "q" n => densityModularThreeGenericStructure n

/-- The density estimate at 3 on the characteristic-zero levels used in Theorem 1.5. -/
theorem densityModularThreeGeneric_densityBound (n : ℕ) :
    SporadicLifts.DensityBound (q n) (684 * (3 * 4 ^ n)) 96 :=
  densityModularThreeGeneric_densityBound_of_dyadicOneCoordinateHeightBounds n
    (numberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds ℚ (AlgebraicClosure ℚ))

/-- The geometric isogeny class of 1225.b2 contains infinitely many distinct
j-invariants of sporadic points on X₁(37·2^(n+1)), with the explicit closed
point degree bound obtained from the tower of isogenies. -/
theorem theorem15_sporadic :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (q n) x ∧
          (q n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_of_dyadicOneCoordinateHeightBounds
    (numberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds ℚ (AlgebraicClosure ℚ))

#print axioms densityModularThreeGeneric_densityBound
#print axioms theorem15_sporadic

end
end NajmanSupersingular.YOneModel
