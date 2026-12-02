import DensityModularTheorem15MordellLang
import DensityMordellLangQuotientRound4ArithmeticAssembly

/-! # Theorem 1.5 from arithmetic finite-stabilizer non-density -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "q" n => densityModularThreeGenericStructure n

/-- Finite-stabilizer non-density gives the characteristic-three density bound. -/
theorem densityModularThreeGeneric_densityBound_of_arithmeticNonDensity (n : ℕ)
    (hND : MordellLangFiniteStabilizerNonDensity (L := AlgebraicClosure ℚ) ℚ) :
    SporadicLifts.DensityBound (q n) (684 * (3 * 4 ^ n)) 96 :=
  densityModularThreeGeneric_densityBound_of_rationalMordellLang n
    (mordellLangRationalCosetCover_of_abelianSubvarietySchemeQuotients hND
      rational_abelianSubvarietySchemeQuotients)

/-- The actual sporadicity theorem from arithmetic finite-stabilizer non-density. -/
theorem theorem15_sporadic_of_arithmeticNonDensity
    (hND : MordellLangFiniteStabilizerNonDensity (L := AlgebraicClosure ℚ) ℚ) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (q n) x ∧
          (q n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_of_rationalMordellLang
    (mordellLangRationalCosetCover_of_abelianSubvarietySchemeQuotients hND
      rational_abelianSubvarietySchemeQuotients)

#print axioms densityModularThreeGeneric_densityBound_of_arithmeticNonDensity
#print axioms theorem15_sporadic_of_arithmeticNonDensity

end
end NajmanSupersingular.YOneModel
