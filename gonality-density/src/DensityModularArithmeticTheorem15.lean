import DensityModularArithmeticAssembly
import DensityDegreeDivisorProjective
import ModularCanonicalThreeFibreJMaps

/-! # The arithmetic inputs to Theorem 1.5 -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every proper representative of the degree-divisor functor of the actual modular curve
over F₉ is projective. -/
theorem densityModularThreeNine_isProjective_degreeDivisor (n d : ℕ)
    {H : Over (baseField TernaryNine)} [IsProper H.hom]
    (e : (relativeEffectiveCartierDegreeSubfunctor
      (densityModularThreeNineStructure n) d).toFunctor.RepresentableBy H) :
    letI : H.left.Over (baseField TernaryNine) := ⟨H.hom⟩
    H.left.IsProjectiveOver TernaryNine := by
  let X := densityModularThreeNine n
  let j := densityModularThreeNineJMap n
  have hf : IsFinite j := densityModularThreeNineJMap_isFinite n
  have hj := densityModularThreeNineJMap_isOver n
  have hp : IsProper (X ↘ baseField TernaryNine) := densityModularThreeNineStructure_isProper n
  have hs : SmoothOfRelativeDimension 1 (X ↘ baseField TernaryNine) :=
    densityModularThreeNineStructure_smoothOfRelativeDimension n
  have hi : GeometricallyIntegral (X ↘ baseField TernaryNine) :=
    densityModularThreeNineStructure_geometricallyIntegral n
  exact isProjectiveOver_degreeDivisor_of_finite_to_projectiveLine j e

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 1.5 on the actual canonical rational models, from arithmetic neutral Picard
representability and the rational Mordell–Lang coset cover. -/
theorem theorem15_sporadic_of_arithmeticInputs
    (hPic : ∀ n, HasPicardComponent (densityModularThreeStructure n) 0)
    (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (densityModularThreeGenericStructure n) x ∧
          (densityModularThreeGenericStructure n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n := by
  apply theorem15_sporadic_of_neutralPicard hPic hML
  intro n d H hH r
  let P := (Over.pullback densityThreeNineBase).obj H
  have hPr : IsProper P.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom densityThreeNineBase) hH
  exact densityModularThreeNine_isProjective_degreeDivisor n d
    (relativeDivisorBaseChangeRepresentableBy
      (densityModularThreeStructure n) densityThreeNineBase r)

#print axioms densityModularThreeNine_isProjective_degreeDivisor
#print axioms theorem15_sporadic_of_arithmeticInputs

end
end NajmanSupersingular.YOneModel
