import DensityModularRationalAbelPacket
import DensityPicardActualModularHensel
import DensityModularHenselGenericTranslate
import DensityModularHenselSpecialization
import DensityModularDivisorFamilyOfImmersion

/-! # Theorem 1.5 reduced to rational Mordell–Lang -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "p" n => densityModularThreeStructure n
local notation "q" n => densityModularThreeGenericStructure n
local notation "fₕ" n => densityModularThreeHenselStructure n

local instance (n : ℕ) : IsProper (p n) := (densityModularThreeStructure_good n).2.1
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (p n) := (densityModularThreeStructure_good n).1
local instance (n : ℕ) : IsProper (q n) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback densityThreeGenericBase (p n)).flip inferInstance
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (q n) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback densityThreeGenericBase (p n)).flip inferInstance
local instance (n : ℕ) : IsProper (fₕ n) :=
  (densityModularThreeHenselStructure_good n).2.1
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (fₕ n) :=
  (densityModularThreeHenselStructure_good n).1

set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational Mordell–Lang coset cover supplies the family required by the actual
characteristic-three density argument, through the ordinary Henselization at three. -/
theorem hasLevelDivisorSpecialization_of_rationalMordellLang
    (n : ℕ) (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J) :
    HasLevelDivisorSpecialization n := by
  intro d hd hInf
  obtain ⟨H, hH, ⟨r⟩⟩ := densityModularThree_exists_properDegreeDivisorRepresentative n d
  obtain ⟨hPℚ, h₀ℚ, hCℚ, hβℚ, A, i, y, hi, hDim, hGen⟩ :=
    exists_densityModularThreeRational_abelPacket n d hd hML hInf r
  let : HasPicardScheme (q n) := hPℚ
  let : HasPicardComponent (q n) 0 := h₀ℚ
  let rℚ := relativeDivisorBaseChangeRepresentableBy (p n) densityThreeGenericBase r
  have : IsClosedImmersion (effectiveDivisorAbelMorphism (q n) rℚ).left := hβℚ
  obtain ⟨h₀, hP, hJ, _, _, hClosed, _, hAbel⟩ :=
    exists_densityModularThreeHensel_picardAndClosedAbel n
  let : HasPicardComponent (fₕ n) 0 := h₀
  let : HasPicardScheme (fₕ n) := hP
  let Hₕ := (Over.pullback densityThreeHenselBase).obj H
  have hHₕ : IsProper Hₕ.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom densityThreeHenselBase) hH
  let rₕ := relativeDivisorBaseChangeRepresentableBy (p n) densityThreeHenselBase r
  let β := effectiveDivisorAbelMorphism (fₕ n) rₕ
  have hβ : IsClosedImmersion β.left := hAbel d hHₕ rₕ hd
  obtain ⟨iₕ, yₕ, hiₕ, hDimₕ, hGenₕ⟩ :=
    exists_densityModularThreeHenselGeneric_effectiveAbelTranslate n d rℚ rₕ A i hDim y hGen
  let G := Grp.mk (picardComponent (fₕ n) 0)
  let P := Grp.mk (picardScheme (fₕ n))
  let u := picardComponentι (fₕ n) 0
  have hGP : IsProper G.X.hom := hJ
  have hCu : IsClosedImmersion u.left := hClosed
  obtain ⟨B, w, hB, hw⟩ := exists_threeNine_divisorParameter_of_henselTranslate
    G P u (A.baseChange modularThreeHenselFraction) iₕ hDimₕ β yₕ hGenₕ
  exact hasVaryingSpecialDivisorFamily_of_closed_divisor_immersion n d hH r B hB w hw

/-- The density bound on the actual canonical rational fibre, from rational Mordell–Lang. -/
theorem densityModularThreeGeneric_densityBound_of_rationalMordellLang (n : ℕ)
    (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J) :
    SporadicLifts.DensityBound (q n) (684 * (3 * 4 ^ n)) 96 :=
  densityModularThreeGeneric_densityBound_of_divisorSpecialization n
    (hasLevelDivisorSpecialization_of_rationalMordellLang n hML)

/-- Theorem 1.5 for the actual canonical rational modular curves, from the rational
Mordell–Lang coset cover for abelian varieties. -/
theorem theorem15_sporadic_of_rationalMordellLang
    (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (q n) x ∧
          (q n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_of_divisorSpecialization fun n ↦
    hasLevelDivisorSpecialization_of_rationalMordellLang n hML

#print axioms hasLevelDivisorSpecialization_of_rationalMordellLang
#print axioms densityModularThreeGeneric_densityBound_of_rationalMordellLang
#print axioms theorem15_sporadic_of_rationalMordellLang

end
end NajmanSupersingular.YOneModel
