import DensityPicardWittAbelFamily
import DensityPicardDegreeZeroGroupBaseChange
import ModularCanonicalThreeAgreement

/-!
# The actual modular Jacobian over the geometric DVR at three

The canonical arithmetic models at the levels of the paper base change
to smooth proper curves over `W(𝔽̄₃)`. Their relative Picard schemes,
degree-zero abelian schemes and proper Abel maps are constructed here.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "R" => modularThreeDVR
local notation "W" => geometricWittDVR 3
local notation "S" => Spec (CommRingCat.of (geometricWittDVR 3))

/-- The localization at three maps to the geometric Witt DVR. -/
def modularThreeToGeometricWitt : R →+* W :=
  IsLocalization.lift (M := modularThreePrime.asIdeal.primeCompl)
    (g := Int.castRingHom W) fun s ↦ by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change (WittVector.constantCoeff : W →+* TernaryGeom) (s.val : W) ≠ 0
      rw [map_intCast, ← map_intCast (algebraMap (ZMod 3) TernaryGeom)]
      exact (map_ne_zero _).mpr (fun h ↦ s.property (RingHom.mem_ker.mpr h))

local instance : Algebra R W := modularThreeToGeometricWitt.toAlgebra

/-- The change of base from the geometric Witt DVR to the arithmetic DVR at three. -/
abbrev densityThreeWittBase : S ⟶ Spec (.of R) := Spec.algebraMap R W

/-- The base change of the normalized modular curve at the levels of
Theorem 1.5 to the geometric Witt DVR. -/
abbrev densityModularWittModel (k : ℕ) :=
  pullback densityThreeWittBase (densityModularThreeStructure k)

abbrev densityModularWittStructure (k : ℕ) : densityModularWittModel k ⟶ S :=
  pullback.fst _ _

private instance (k : ℕ) : (densityModularThreeModel k).Over (Spec (.of R)) :=
  ⟨densityModularThreeStructure k⟩

private instance (k : ℕ) : (densityModularWittModel k).Over S :=
  ⟨densityModularWittStructure k⟩

/-- The canonical curve over the arithmetic DVR is finite over its projective j-line. -/
theorem densityModularThree_exists_finite_map (k : ℕ) :
    ∃ j : densityModularThreeModel k ⟶ projectiveLine R, IsFinite j ∧ j.IsOver (Spec (.of R)) := by
  let N := towerLevel k
  let B := PrimeToLevelRing N
  let h := towerLevel_nonzero_char_three k (ZMod 3)
  let : Algebra B R := (modularThreeBaseRingMap N h).toAlgebra
  let X := normalizedModularJLine N
  let : X.Over (Spec (.of B)) := ⟨modularNormalizationStructure N⟩
  let π := modularNormalizationToJLine N
  have : IsFinite π := modularNormalizationToJLine_isFinite N (towerLevel_ge_four k)
  let : π.IsOver (Spec (.of B)) := ⟨rfl⟩
  have hp : IsPullback (pullback.snd (modularThreeBaseMap N h) (modularNormalizationStructure N))
      (densityModularThreeModel k ↘ Spec (.of R)) (X ↘ Spec (.of B)) (Spec.algebraMap B R) :=
    (IsPullback.of_hasPullback _ _).flip
  exact exists_finite_to_projectiveLine_of_affine_baseChange hp π

private theorem densityModularWitt_exists_finite_map (k : ℕ) :
    ∃ j : densityModularWittModel k ⟶ projectiveLine W, IsFinite j ∧ j.IsOver S := by
  obtain ⟨j, hj, hjo⟩ := densityModularThree_exists_finite_map k
  exact exists_finite_to_projectiveLine_of_affine_baseChange
    (IsPullback.of_hasPullback (Spec.algebraMap R W) (densityModularThreeStructure k)).flip j

/-- The actual base-changed modular family has good reduction over the
geometric Witt DVR. -/
theorem densityModularWittStructure_good (k : ℕ) :
    SmoothOfRelativeDimension 1 (densityModularWittStructure k) ∧
      IsProper (densityModularWittStructure k) ∧ GeometricallyIntegral (densityModularWittStructure k) := by
  obtain ⟨hs, hp, hi⟩ := densityModularThreeStructure_good k
  have h := (IsPullback.of_hasPullback (Spec.algebraMap R W) (densityModularThreeStructure k)).flip
  exact ⟨MorphismProperty.of_isPullback h hs, MorphismProperty.of_isPullback h hp,
    MorphismProperty.of_isPullback h hi⟩

private instance (k : ℕ) : SmoothOfRelativeDimension 1 (densityModularWittStructure k) :=
  (densityModularWittStructure_good k).1
private instance (k : ℕ) : IsProper (densityModularWittStructure k) :=
  (densityModularWittStructure_good k).2.1
private instance (k : ℕ) : GeometricallyIntegral (densityModularWittStructure k) :=
  (densityModularWittStructure_good k).2.2

private instance (k : ℕ) : SmoothOfRelativeDimension 1 (densityModularWittModel k ↘ S) :=
  (densityModularWittStructure_good k).1
private instance (k : ℕ) : IsProper (densityModularWittModel k ↘ S) :=
  (densityModularWittStructure_good k).2.1
private instance (k : ℕ) : GeometricallyIntegral (densityModularWittModel k ↘ S) :=
  (densityModularWittStructure_good k).2.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual degree-zero Picard sheaf of the modular family over the
geometric Witt DVR is represented by an abelian scheme. -/
theorem exists_densityModularWittJacobian (k : ℕ) :
    ∃ A : AbelianScheme S, Nonempty
      ((relativePicardDegreeFppfSubfunctor (densityModularWittStructure k) 0).toFunctor.RepresentableBy
        A.toOver) := by
  obtain ⟨j, hj, hjo⟩ := densityModularWitt_exists_finite_map k
  exact ⟨picardComponentZeroAbelianScheme_of_wittVector 3 j,
    ⟨picardComponentZeroAbelianScheme_of_wittVector_representableBy 3 j⟩⟩

/-- The full relative Picard scheme of the same modular model exists. -/
theorem densityModularWitt_hasPicardScheme (k : ℕ) :
    HasPicardScheme (densityModularWittStructure k) := by
  obtain ⟨j, hj, hjo⟩ := densityModularWitt_exists_finite_map k
  exact hasPicardScheme_of_wittVector 3 j

set_option backward.isDefEq.respectTransparency false in
/-- The full Picard scheme of the canonical modular Witt family is separated. -/
theorem densityModularWitt_picardScheme_isSeparated (k : ℕ) :
    letI : HasPicardScheme (densityModularWittStructure k) := densityModularWitt_hasPicardScheme k
    IsSeparated (picardScheme (densityModularWittStructure k)).hom := by
  obtain ⟨j, hj, hjo⟩ := densityModularWitt_exists_finite_map k
  exact isSeparated_picardScheme_of_wittVector 3 j

set_option backward.isDefEq.respectTransparency false in
/-- The divisor Abel map on the actual modular family is proper and
its source and Abel class commute with arbitrary base change. -/
theorem exists_densityModularWitt_properAbelMorphism (k d : ℕ) :
    letI : HasPicardScheme (densityModularWittStructure k) := densityModularWitt_hasPicardScheme k
    ∃ (H : Over S) (r : (relativeEffectiveCartierDegreeSubfunctor
        (densityModularWittStructure k) d).toFunctor.RepresentableBy H),
      IsProper (effectiveDivisorAbelMorphism (densityModularWittStructure k) r).left ∧
      ∀ {T : Scheme.{0}} (a : T ⟶ S),
        effectiveDivisorAbelMorphism (pullback.fst a (densityModularWittStructure k))
          (relativeDivisorBaseChangeRepresentableBy (densityModularWittStructure k) a r) ≫
          (picardSchemeBaseChangeIso (densityModularWittStructure k) a).hom =
          (Over.pullback a).map (effectiveDivisorAbelMorphism (densityModularWittStructure k) r) := by
  obtain ⟨j, hj, hjo⟩ := densityModularWitt_exists_finite_map k
  exact exists_proper_effectiveDivisorAbelMorphism_of_wittVector 3 j d

#print axioms modularThreeToGeometricWitt
#print axioms densityModularThree_exists_finite_map
#print axioms densityModularWittStructure_good
#print axioms exists_densityModularWittJacobian
#print axioms densityModularWitt_hasPicardScheme
#print axioms densityModularWitt_picardScheme_isSeparated
#print axioms exists_densityModularWitt_properAbelMorphism

end
end GonalityDensity
