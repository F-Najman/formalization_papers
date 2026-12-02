import ModularCanonicalThreeAbel
import ModularCanonicalThreeTateSection
import DensityModularSpecializedTranslate
import DensityPicardComponentCompatibility
import DensityPicardDegreeComponentClosed
import DensityMordellLangEffectiveTranslate
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import DensityPicardArithmeticPointed
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-! # The density proof from arithmetic Picard representability and Mordell–Lang -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open Scheme
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent
open scoped Obj

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "R₃" => modularThreeDVR
local notation "S₃" => Spec (CommRingCat.of modularThreeDVR)
local notation "η₃" => densityThreeGenericBase
local notation "s₃" => Spec.algebraMap modularThreeDVR (IsLocalRing.ResidueField modularThreeDVR)
local notation "p" n => densityModularThreeStructure n
local notation "q" n => densityModularThreeGenericStructure n
local notation "Xη" n => densityModularThreeGeneric n

local instance (n : ℕ) : IsProper (p n) := (densityModularThreeStructure_good n).2.1
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (p n) := (densityModularThreeStructure_good n).1
local instance (n : ℕ) : GeometricallyIntegral (p n) := (densityModularThreeStructure_good n).2.2
local instance (n : ℕ) : (densityModularThreeModel n).Over S₃ := ⟨p n⟩

local instance (n : ℕ) : IsProper (q n) := inferInstanceAs
  (IsProper (pullback.fst densityThreeGenericBase (p n)))
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (q n) := inferInstanceAs
  (SmoothOfRelativeDimension 1 (pullback.fst densityThreeGenericBase (p n)))
local instance (n : ℕ) : GeometricallyIntegral (q n) := inferInstanceAs
  (GeometricallyIntegral (pullback.fst densityThreeGenericBase (p n)))
local instance (n : ℕ) : (Xη n).Over (Spec (.of ℚ)) := ⟨q n⟩

local instance (n : ℕ) : IsProper (densityModularThreeModel n ↘ S₃) :=
  (densityModularThreeStructure_good n).2.1
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (densityModularThreeModel n ↘ S₃) :=
  (densityModularThreeStructure_good n).1
local instance (n : ℕ) : GeometricallyIntegral (densityModularThreeModel n ↘ S₃) :=
  (densityModularThreeStructure_good n).2.2

local instance (n : ℕ) : IsProper ((Xη n) ↘ Spec (.of ℚ)) := inferInstanceAs (IsProper (q n))
local instance (n : ℕ) : SmoothOfRelativeDimension 1 ((Xη n) ↘ Spec (.of ℚ)) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (q n))
local instance (n : ℕ) : GeometricallyIntegral ((Xη n) ↘ Spec (.of ℚ)) :=
  inferInstanceAs (GeometricallyIntegral (q n))

local instance genericCurve (n : ℕ) : (Xη n).IsCurveOver ℚ := by
  have h : SmoothOfRelativeDimension 1 (q n) := inferInstance
  have hPr : IsProper (q n) := inferInstance
  have hInt : IsIntegral (Xη n) := GeometricallyIntegral.isIntegral_of_subsingleton (q n)
  exact ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension (q n)⟩

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- The closed Abel specialization and numerical density proof follow from a proper
arithmetic degree-zero Picard representative, the rational Mordell–Lang coset cover,
and projectivity of the special divisor schemes. -/
theorem hasLevelDivisorSpecialization_of_arithmeticPicard
    (n : ℕ) [HasPicardComponent (p n) 0]
    [IsProper (picardComponent (p n) 0).hom]
    [GeometricallyIntegral (picardComponent (p n) 0).hom]
    (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J)
    (hProj : ∀ d {H : Over S₃}, IsProper H.hom →
      (relativeEffectiveCartierDegreeSubfunctor (p n) d).toFunctor.RepresentableBy H →
      let P := (Over.pullback densityThreeNineBase).obj H
      letI : P.left.Over (baseField TernaryNine) := ⟨P.hom⟩
      P.left.IsProjectiveOver TernaryNine) :
    HasLevelDivisorSpecialization n := by
  intro d hd hInf
  let C := densityModularThreeModel n
  let f := p n
  let Cη := Xη n
  let fη := q n
  let j := densityModularThreeJMap n
  have hj : IsFinite j := densityModularThreeJMap_isFinite n
  have hjo : j.IsOver S₃ := ⟨densityModularThreeJMap_comp n⟩
  obtain ⟨s, hs⟩ := exists_densityModularThree_section n
  let : ∀ m : ℤ, HasPicardComponent (C ↘ S₃) m := fun m ↦ hasPicardComponent_of_section f s hs m
  let : HasPicardScheme (C ↘ S₃) := hasPicardScheme_of_represented_degree_components j
  let : HasPicardScheme (p n) := inferInstanceAs (HasPicardScheme (C ↘ S₃))
  let J := picardComponent (p n) 0
  let i₀ := picardComponentι (p n) 0
  have hC₀ : IsClosedImmersion i₀.left :=
    isClosedImmersion_picardComponentι_of_finite_to_projectiveLine j 0
  have hUnit : IsClosedImmersion η[J].left := by
    have hm : Mono (η[J].left ≫ J.hom) := by rw [Over.w η[J]]; change Mono (𝟙 S₃); infer_instance
    have hM : Mono η[J].left := mono_of_mono η[J].left J.hom
    have hPr : IsProper (η[J].left ≫ J.hom) := by rw [Over.w η[J]]; infer_instance
    exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
      ⟨IsProper.of_comp η[J].left J.hom, hM⟩
  have hη : η[J] ≫ i₀ = η[picardScheme (p n)] :=
    IsMonHom.one_hom i₀
  have hUnitFull : IsClosedImmersion η[picardScheme (p n)].left := by
    rw [← hη, Over.comp_left]
    infer_instance
  have hSep : IsSeparated (picardScheme (p n)).hom :=
    isSeparated_of_isClosedImmersion_one (picardScheme (p n))
  obtain ⟨H, hH, ⟨r⟩⟩ := densityModularThree_exists_properDegreeDivisorRepresentative n d
  let β := effectiveDivisorAbelMorphism (p n) r
  let rη := relativeDivisorBaseChangeRepresentableBy (p n) η₃ r
  let βη := effectiveDivisorAbelMorphism (q n) rη
  let : HasPicardComponent (p n) (d : ℤ) := hasPicardComponent_of_section f s hs d
  let : HasPicardComponent (q n) (d : ℤ) := hasPicardComponent_baseChange_degree (p n) η₃ (d : ℤ)
  let : HasPicardComponent (q n) 0 := hasPicardComponent_baseChange_degree (p n) η₃ 0
  let : HasPicardScheme (Cη ↘ Spec (.of ℚ)) := inferInstanceAs (HasPicardScheme (q n))
  let : HasPicardComponent (Cη ↘ Spec (.of ℚ)) (d : ℤ) :=
    inferInstanceAs (HasPicardComponent (q n) (d : ℤ))
  let : HasPicardComponent (Cη ↘ Spec (.of ℚ)) 0 := inferInstanceAs (HasPicardComponent (q n) 0)
  let G := Grp.mk J
  let Jη := picardComponent (q n) 0
  let e := picardDegreeComponentBaseChangeIso (p n) η₃ 0
  let E := picardSchemeBaseChangeIso (p n) η₃
  let P := Grp.mk (picardScheme (p n))
  let Pη := ((Over.pullback η₃).mapGrp.obj P).X
  let Gη := ((Over.pullback η₃).mapGrp.obj G).X
  have hJηProper : IsProper Jη.hom := by
    rw [← Over.w e.hom, MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom.left]
    exact MorphismProperty.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback J.hom η₃) (inferInstanceAs (IsProper J.hom))
  have hJηInt : GeometricallyIntegral Jη.hom := by
    rw [← Over.w e.hom, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral e.hom.left]
    exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (IsPullback.of_hasPullback J.hom η₃) (inferInstanceAs (GeometricallyIntegral J.hom))
  have : IsProper (picardComponent (Cη ↘ Spec (.of ℚ)) 0).hom := hJηProper
  have : GeometricallyIntegral (picardComponent (Cη ↘ Spec (.of ℚ)) 0).hom := hJηInt
  have hClosed : IsClosedImmersion βη.left :=
    isClosedImmersion_densityModularThreeAbel_generic n r hd
  have : IsClosedImmersion (effectiveDivisorAbelMorphism (Cη ↘ Spec (.of ℚ)) rη).left := hClosed
  have hBelow : d < gonality ℚ Cη.functionField := by
    exact densityModularThree_degree_lt_rationalGonality n d hd
  have hInfinite : Infinite (ClosedPointsOfDegree (k := ℚ) (X := Cη) d) := by
    change (SporadicLifts.pointsOfDegree (q n) d).Infinite at hInf
    exact Set.infinite_coe_iff.mpr hInf
  obtain ⟨A, i, y, hI, hDim, _, hGen⟩ := exists_effective_rational_abelian_translate
    (C := Cη) (hML _) hBelow hInfinite rη
  have hEGroup : IsMonHom (N := Pη) E.hom := isMonHom_picardSchemeBaseChangeIso_hom (p n) η₃
  have hE0Group : IsMonHom (N := Gη) e.hom :=
    isMonHom_picardDegreeComponentBaseChangeIso_hom_zero (p n) η₃
  let i' : Grp.mk A.toOver ⟶ (Over.pullback η₃).mapGrp.obj G := i ≫ Grp.ofHom e.hom
  have hi' : IsClosedImmersion i'.hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (i.hom.hom.left ≫ e.hom.left))
  have hβ : βη ≫ E.hom = (Over.pullback η₃).map β :=
    effectiveDivisorAbelMorphism_baseChange (p n) η₃ r
  have hι : e.hom ≫ (Over.pullback η₃).map i₀ = picardComponentι (q n) 0 ≫ E.hom :=
    picardDegreeComponentBaseChangeIso_hom_comp_ι (p n) η₃ 0
  let u : 𝟙_ (Over (Spec (.of ℚ))) ⟶ Pη := y ≫ (Over.pullback η₃).map β
  have hu : (y ≫ βη) ≫ E.hom = u := by rw [Category.assoc, hβ]
  have hTrans :
      ((i.hom.hom ≫ picardComponentι (q n) 0) ≫ (leftTranslation (y ≫ βη)).hom) ≫ E.hom =
        (i'.hom.hom ≫ (Over.pullback η₃).map i₀) ≫ (leftTranslation u).hom := by
    change _ = ((i.hom.hom ≫ e.hom) ≫ (Over.pullback η₃).map i₀) ≫ (leftTranslation u).hom
    rw [Category.assoc, leftTranslation_hom_comp E.hom (y ≫ βη), hu,
      ← Category.assoc, Category.assoc i.hom.hom, ← hι, ← Category.assoc]
  have hGen' : Set.range ((i'.hom.hom ≫ (Over.pullback η₃).map i₀) ≫ (leftTranslation u).hom).left ⊆
      Set.range ((Over.pullback η₃).map β).left := by
    rw [← hTrans, ← hβ]
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hGen (Set.mem_range_self z)
    exact ⟨w, congrArg E.hom.left hw⟩
  have hClosed₀ : IsClosedImmersion ((Over.pullback s₃).map β).left :=
    (isClosedImmersion_baseChange_effectiveDivisorAbelMorphism_iff (p n) r s₃).mpr
      (isClosedImmersion_densityModularThreeAbel_baseChange n r hd s₃)
  obtain ⟨B, w, hB, hw⟩ := exists_densityModularThreeNine_closedAbelFamily_of_genericTranslate
    n d G i₀ A i' hDim r hClosed₀ y hGen'
  let H₉ := (Over.pullback densityThreeNineBase).obj H
  let : H₉.left.Over (baseField TernaryNine) := ⟨H₉.hom⟩
  let : B.toScheme.Over (baseField TernaryNine) := ⟨B.toOver.hom⟩
  have hPH : H₉.left.IsProjectiveOver TernaryNine := hProj d hH r
  let β₉ := effectiveDivisorAbelMorphism (densityModularThreeNineStructure n)
    (relativeDivisorBaseChangeRepresentableBy (p n) densityThreeNineBase r)
  have hwMono : Mono w.left := mono_of_mono w.left β₉.left
  have hProperH₉ : IsProper H₉.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom densityThreeNineBase) hH
  have hwProper : IsProper w.left := by
    have : IsProper (w.left ≫ H₉.hom) := by rw [Over.w w]; exact B.isProper
    exact IsProper.of_comp w.left H₉.hom
  have hwClosed : IsClosedImmersion w.left :=
    (IsClosedImmersion.iff_isProper_and_mono w.left).mpr ⟨hwProper, hwMono⟩
  have hwOver : w.left.IsOver (baseField TernaryNine) := ⟨Over.w w⟩
  have hBP : B.toScheme.IsProjectiveOver TernaryNine :=
    Scheme.IsProjectiveOver.of_isClosedImmersion TernaryNine w.left
  exact hasVaryingSpecialDivisorFamily_of_closed_abel_lift n d B hB hBP
    (relativeDivisorBaseChangeRepresentableBy (p n) densityThreeNineBase r) w

/-- The assembly only needs existence of the arithmetic neutral Picard representative,
because its geometric properties descend from the checked étale stage. -/
theorem hasLevelDivisorSpecialization_of_neutralPicard
    (n : ℕ) [HasPicardComponent (p n) 0]
    (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J)
    (hProj : ∀ d {H : Over S₃}, IsProper H.hom →
      (relativeEffectiveCartierDegreeSubfunctor (p n) d).toFunctor.RepresentableBy H →
      let P := (Over.pullback densityThreeNineBase).obj H
      letI : P.left.Over (baseField TernaryNine) := ⟨P.hom⟩
      P.left.IsProjectiveOver TernaryNine) :
    HasLevelDivisorSpecialization n := by
  obtain ⟨_, J, ⟨rJ⟩, _⟩ :=
    exists_densityModularThreePicard_and_properAbel_of_degreeZeroRepresentability n
  let e := (picardComponentRepresentableBy (p n) 0).uniqueUpToIso rJ
  have hJ : GeometricallyIntegral J.toOver.hom := inferInstance
  have hProp : IsProper (picardComponent (p n) 0).hom := by
    rw [← Over.w e.hom, MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom.left]
    exact J.isProper
  have hInt : GeometricallyIntegral (picardComponent (p n) 0).hom := by
    rw [← Over.w e.hom, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral e.hom.left]
    exact hJ
  exact hasLevelDivisorSpecialization_of_arithmeticPicard n hML hProj

/-- Theorem 1.5 on the canonical rational models follows from neutral Picard
representability, rational Mordell–Lang and the projectivity of the divisor schemes. -/
theorem theorem15_sporadic_of_neutralPicard
    (hPic : ∀ n, HasPicardComponent (p n) 0)
    (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J)
    (hProj : ∀ n d {H : Over S₃}, IsProper H.hom →
      (relativeEffectiveCartierDegreeSubfunctor (p n) d).toFunctor.RepresentableBy H →
      let P := (Over.pullback densityThreeNineBase).obj H
      letI : P.left.Over (baseField TernaryNine) := ⟨P.hom⟩
      P.left.IsProjectiveOver TernaryNine) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (densityModularThreeGenericStructure n) x ∧
          (densityModularThreeGenericStructure n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_of_divisorSpecialization fun n ↦
    let := hPic n
    hasLevelDivisorSpecialization_of_neutralPicard n hML (hProj n)

#print axioms hasLevelDivisorSpecialization_of_arithmeticPicard
#print axioms hasLevelDivisorSpecialization_of_neutralPicard
#print axioms theorem15_sporadic_of_neutralPicard

end
end NajmanSupersingular.YOneModel
