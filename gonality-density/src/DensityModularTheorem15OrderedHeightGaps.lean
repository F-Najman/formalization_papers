import DensityModularTheorem15ArithmeticNonDensity
import DensityMordellLangOrderedGapReduction

/-! # Theorem 1.5 from ordered height gaps on the actual reduced subvarieties -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "q" n => densityModularThreeGenericStructure n

/-- The height-gap input is only required for the actual positive-dimensional,
geometrically integral, reduced closed models having finite geometric stabilizer. -/
def RationalFiniteStabilizerHeightGaps : Prop :=
  ∀ (J : AbelianVariety ℚ) (Z : Set J.toScheme) (hZ : IsClosed Z),
    GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom →
    ¬ Z.Subsingleton →
    (translationStabilizerLocus (J.baseChange (AlgebraicClosure ℚ))
      (abelianBaseChangeProjection (L := AlgebraicClosure ℚ) J ⁻¹' Z)).Finite →
    Nonempty (RationalOrderedHeightGap (mordellLangReducedSubvariety J Z hZ))

/-- The actual density bound in characteristic three from the ordered height-gap input. -/
theorem densityModularThreeGeneric_densityBound_of_orderedHeightGaps (n : ℕ)
    (hGap : RationalFiniteStabilizerHeightGaps) :
    SporadicLifts.DensityBound (q n) (684 * (3 * 4 ^ n)) 96 :=
  densityModularThreeGeneric_densityBound_of_arithmeticNonDensity n
    (mordellLangFiniteStabilizerNonDensity_of_orderedHeightGap hGap)

/-- The sporadicity assertion of Theorem 1.5 from the ordered height-gap input. -/
theorem theorem15_sporadic_of_orderedHeightGaps (hGap : RationalFiniteStabilizerHeightGaps) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (q n) x ∧
          (q n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_of_arithmeticNonDensity
    (mordellLangFiniteStabilizerNonDensity_of_orderedHeightGap hGap)

#print axioms densityModularThreeGeneric_densityBound_of_orderedHeightGaps
#print axioms theorem15_sporadic_of_orderedHeightGaps

end
end NajmanSupersingular.YOneModel
