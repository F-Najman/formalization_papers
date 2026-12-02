import SectionFiveGoodPrimeInfinity
import SectionFiveThreeTorsionAffine

/-! # The two-local curve at odd level divisible by three -/

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel

namespace SectionFive.GoodPrime

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- At an odd level divisible by three, the normalization over `ℤ_(2)` has good reduction
once its characteristic-two Tate boundary is known to be regular. -/
theorem model_good_two_of_infinity_regular (N : ℕ) [NeZero N] (hN : 4 ≤ N)
    (h3 : 3 ∣ N) (h2 : ¬ 2 ∣ N)
    (hInfinity :
      letI := modularJLineCoefficientAlgebra N (ZMod 2) (level_nonzero_residue 2 N h2)
      ∀ y : canonicalJLineModelOverField N (ZMod 2),
        canonicalJLineMapOverField N (ZMod 2) y ∈ Set.range (projectiveLine.infinitySection (ZMod 2)) →
        IsRegularLocalRing ((canonicalJLineModelOverField N (ZMod 2)).presheaf.stalk y)) :
    SmoothOfRelativeDimension 1 (modelStructure 2 N h2) ∧
      IsProper (modelStructure 2 N h2) ∧ GeometricallyIntegral (modelStructure 2 N h2) := by
  have : IsFinite (primeToLevelModularAffineJMap N) := SectionFive.ThreeTorsionChart.modularAffine_finite N hN h3
  exact model_good_of_infinity_regular_of_affine_finite 2 N h2 hN hInfinity

/-- The two-local curve has good reduction once the punctured Tate sign quotient is
identified with the actual modular moduli scheme. -/
theorem model_good_two_of_signComparison (N : ℕ) [NeZero N] (hN : 4 ≤ N)
    (h3 : 3 ∣ N) (h2 : ¬ 2 ∣ N) (hSign : HasPuncturedSignComparison N) :
    SmoothOfRelativeDimension 1 (modelStructure 2 N h2) ∧
      IsProper (modelStructure 2 N h2) ∧ GeometricallyIntegral (modelStructure 2 N h2) := by
  apply model_good_two_of_infinity_regular N hN h3 h2
  let _ := modularJLineCoefficientAlgebra N (ZMod 2) (level_nonzero_residue 2 N h2)
  intro y hy
  exact canonicalJLine_regular_stalk_of_infinity_tame_of_signComparison N (ZMod 2) hN hSign y hy

#print axioms model_good_two_of_infinity_regular
#print axioms model_good_two_of_signComparison

end
end SectionFive.GoodPrime
