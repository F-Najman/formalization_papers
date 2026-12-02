import DensityModularArithmeticAssembly
import DensityPicardActualModularPerfectFibres
import ModularCanonicalThreeFibreJMaps

/-! # The rational Abel translate on the canonical modular family -/

open AlgebraicGeometry CategoryTheory Limits GonalitySpecialization
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open Scheme

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "S" => Spec (CommRingCat.of modularThreeDVR)
local notation "Sη" => Spec (CommRingCat.of ℚ)
local notation "p" n => densityModularThreeStructure n
local notation "q" n => densityModularThreeGenericStructure n
local notation "Xη" n => densityModularThreeGeneric n

local instance (n : ℕ) : IsProper (p n) := (densityModularThreeStructure_good n).2.1
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (p n) := (densityModularThreeStructure_good n).1
local instance (n : ℕ) : GeometricallyIntegral (p n) := (densityModularThreeStructure_good n).2.2

local instance (n : ℕ) : IsProper (q n) := inferInstanceAs (IsProper (pullback.fst densityThreeGenericBase (p n)))
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (q n) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst densityThreeGenericBase (p n)))
local instance (n : ℕ) : GeometricallyIntegral (q n) :=
  inferInstanceAs (GeometricallyIntegral (pullback.fst densityThreeGenericBase (p n)))

local instance (n : ℕ) : IsProper ((Xη n) ↘ Sη) := inferInstanceAs (IsProper (q n))
local instance (n : ℕ) : SmoothOfRelativeDimension 1 ((Xη n) ↘ Sη) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (q n))
local instance (n : ℕ) : GeometricallyIntegral ((Xη n) ↘ Sη) :=
  inferInstanceAs (GeometricallyIntegral (q n))

local instance (n : ℕ) : (Xη n).IsCurveOver ℚ := by
  have hInt : IsIntegral (Xη n) := GeometricallyIntegral.isIntegral_of_subsingleton (q n)
  exact ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension (q n)⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational coset cover gives a positive-dimensional effective Abel translate in the
rational fibre of any proper representative of the original three-local divisor functor. -/
theorem exists_densityModularThreeRational_abelPacket
    (n d : ℕ) (hd : 96 * d < 684 * (3 * 4 ^ n))
    (hML : ∀ J : AbelianVariety ℚ, MordellLangRationalCosetCover J)
    (hInf : (SporadicLifts.pointsOfDegree (q n) d).Infinite)
    {H : Over S} [IsProper H.hom]
    (r : (relativeEffectiveCartierDegreeSubfunctor (p n) d).toFunctor.RepresentableBy H) :
    ∃ (hP : HasPicardScheme (q n)) (h₀ : HasPicardComponent (q n) 0),
      letI := hP
      letI := h₀
      let β := effectiveDivisorAbelMorphism (q n)
        (relativeDivisorBaseChangeRepresentableBy (p n) densityThreeGenericBase r)
      IsClosedImmersion (picardComponentι (q n) 0).left ∧ IsClosedImmersion β.left ∧
      ∃ (A : AbelianVariety ℚ) (i : Grp.mk A.toOver ⟶ Grp.mk (picardComponent (q n) 0))
        (y : 𝟙_ (Over Sη) ⟶ (Over.pullback densityThreeGenericBase).obj H),
        IsClosedImmersion i.hom.hom.left ∧ 0 < A.dim ∧
        Set.range ((i.hom.hom ≫ picardComponentι (q n) 0) ≫ (leftTranslation (y ≫ β)).hom).left ⊆
          Set.range β.left := by
  let X := Xη n
  let f := q n
  let j := densityModularThreeGenericJMap n
  have hj : IsFinite j := densityModularThreeGenericJMap_isFinite n
  have hjo := densityModularThreeGenericJMap_isOver n
  obtain ⟨hP, J, ⟨rJ⟩, _⟩ :=
    exists_densityModularThreeFibre_picard_and_properAbel n densityThreeGenericBase
  let h₀ : HasPicardComponent f 0 := rJ.isRepresentable
  let : HasPicardComponent f 0 := h₀
  let : HasPicardComponent (X ↘ Sη) 0 := h₀
  let : HasPicardScheme f := hP
  let : HasPicardScheme (X ↘ Sη) := hP
  let e := (picardComponentRepresentableBy f 0).uniqueUpToIso rJ
  have hJ : IsIso e.hom.left := (Over.forget Sη).map_isIso e.hom
  have hQ : GeometricallyIntegral J.toOver.hom := inferInstance
  have hPr : IsProper (picardComponent (X ↘ Sη) 0).hom := by
    change IsProper (picardComponent f 0).hom
    rw [← Over.w e.hom]
    infer_instance
  have hI : GeometricallyIntegral (picardComponent (X ↘ Sη) 0).hom := by
    change GeometricallyIntegral (picardComponent f 0).hom
    rw [← Over.w e.hom]
    infer_instance
  obtain ⟨a, ha⟩ := exists_densityModularThreeGeneric_rational_point n
  let : ∀ m : ℤ, HasPicardComponent (X ↘ Sη) m := fun m ↦ hasPicardComponent_of_section f a ha m
  have hClose : IsClosedImmersion (picardComponentι f 0).left :=
    isClosedImmersion_picardComponentι_of_finite_to_projectiveLine j 0
  let Hη := (Over.pullback densityThreeGenericBase).obj H
  have hHη : IsProper Hη.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom densityThreeGenericBase) inferInstance
  let rη := relativeDivisorBaseChangeRepresentableBy (p n) densityThreeGenericBase r
  let β := effectiveDivisorAbelMorphism f rη
  have hSep : IsSeparated (picardScheme f).hom :=
    TauCeti.AlgebraicGeometry.isSeparated_of_grpObj (picardScheme f)
  have hβ : IsClosedImmersion β.left := by
    apply isClosedImmersion_effectiveDivisorAbelMorphism_of_geometricFieldGonality f rη
    intro K _ _ g
    let E := pullbackRightPullbackFstIso densityThreeGenericBase (p n) g
    rw [fieldMorphismGonality_eq_of_isoOver E (pullbackRightPullbackFstIso_hom_fst _ _ _)]
    exact densityModularThree_degree_lt_gonality_of_fieldPoint n d hd (g ≫ densityThreeGenericBase)
  have hβ' : IsClosedImmersion (effectiveDivisorAbelMorphism (X ↘ Sη) rη).left := hβ
  have hD : HasPicardComponent (X ↘ Sη) (d : ℤ) := inferInstance
  have hBelow : d < gonality ℚ X.functionField :=
    densityModularThree_degree_lt_rationalGonality n d hd
  have hInfinite : Infinite (ClosedPointsOfDegree (k := ℚ) (X := X) d) :=
    Set.infinite_coe_iff.mpr hInf
  obtain ⟨A, i, y, hi, hDim, _, hImage⟩ :=
    exists_effective_rational_abelian_translate (C := X) (hML _) hBelow hInfinite rη
  exact ⟨hP, h₀, hClose, hβ, A, i, y, hi, hDim, hImage⟩

#print axioms exists_densityModularThreeRational_abelPacket

end
end NajmanSupersingular.YOneModel
