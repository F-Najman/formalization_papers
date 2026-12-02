import DensityModularTheorem15ArithmeticNonDensity
import DensityMordellLangProjectiveVojtaReduction

/-! # Theorem 1.5 from the uniform Vojta inequality on actual projective models -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "q" n => densityModularThreeGenericStructure n

/-- The uniform projective Vojta inequality gives the density bound in
characteristic three at every level of the tower. -/
theorem densityModularThreeGeneric_densityBound_of_projectiveVojta (n : ℕ)
    (hV : NumberFieldFiniteStabilizerVojtaLowerBounds ℚ (AlgebraicClosure ℚ)) :
    SporadicLifts.DensityBound (q n) (684 * (3 * 4 ^ n)) 96 :=
  densityModularThreeGeneric_densityBound_of_arithmeticNonDensity n
    (mordellLangFiniteStabilizerNonDensity_of_projectiveVojtaLowerBounds hV)

/-- The uniform projective Vojta inequality supplies the sole remaining input
to the canonical rational sporadicity theorem. -/
theorem theorem15_sporadic_of_projectiveVojta
    (hV : NumberFieldFiniteStabilizerVojtaLowerBounds ℚ (AlgebraicClosure ℚ)) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (q n) x ∧
          (q n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_of_arithmeticNonDensity
    (mordellLangFiniteStabilizerNonDensity_of_projectiveVojtaLowerBounds hV)

#print axioms densityModularThreeGeneric_densityBound_of_projectiveVojta
#print axioms theorem15_sporadic_of_projectiveVojta

end
end NajmanSupersingular.YOneModel
