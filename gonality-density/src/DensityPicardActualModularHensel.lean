import DensityPicardModularHenselBase
import DensityPicardHenselianDescent
import DensityPicardClosedAbelToNeutral
import DensityPicardWittAbelFamily
import ModularCanonicalThreeGeometricGonality
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Actual relative Picard and Abel maps over the Henselian modular DVR

The ordinary Henselization retains the three-element residue field.
The Abel morphisms exist over this DVR and are closed immersions up to
the numerical gonality threshold of the paper.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel
open GonalitySpecialization

namespace GonalityDensity

noncomputable section

local notation "R" => modularThreeDVR
local notation "T" => modularThreeHenselDVR
local notation "S" => Spec (CommRingCat.of modularThreeHenselDVR)
local notation "C" n => densityModularThreeHenselModel n
local notation "f" n => densityModularThreeHenselStructure n

private instance henselProper (k : ℕ) : IsProper (f k) :=
  (densityModularThreeHenselStructure_good k).2.1

private instance henselSmooth (k : ℕ) : SmoothOfRelativeDimension 1 (f k) :=
  (densityModularThreeHenselStructure_good k).1

private instance henselGeometricallyIntegral (k : ℕ) : GeometricallyIntegral (f k) :=
  (densityModularThreeHenselStructure_good k).2.2

set_option backward.isDefEq.respectTransparency false in
/-- The effective relative Picard model and proper Abel maps on the
actual modular model over the Henselian discrete valuation ring. -/
theorem exists_densityModularThreeHenselPicard_and_properAbel (k : ℕ) :
    ∃ (hP : HasPicardScheme (f k)) (J : AbelianScheme S),
      Nonempty ((relativePicardDegreeFppfSubfunctor (f k) 0).toFunctor.RepresentableBy J.toOver) ∧
      ∀ n : ℕ, letI := hP
        ∃ (H : Over S) (r : (relativeEffectiveCartierDegreeSubfunctor (f k) n).toFunctor.RepresentableBy H),
          IsProper (effectiveDivisorAbelMorphism (f k) r).left ∧
          ∀ {Y : Scheme} (g : Y ⟶ S),
            effectiveDivisorAbelMorphism (pullback.fst g (f k))
              (relativeDivisorBaseChangeRepresentableBy (f k) g r) ≫
                (picardSchemeBaseChangeIso (f k) g).hom =
                  (Over.pullback g).map (effectiveDivisorAbelMorphism (f k) r) := by
  let : (densityModularThreeModel k).Over (Spec (.of R)) := ⟨densityModularThreeStructure k⟩
  let : (C k).Over S := ⟨f k⟩
  have : IsProper ((C k) ↘ S) := henselProper k
  have : SmoothOfRelativeDimension 1 ((C k) ↘ S) := henselSmooth k
  have : GeometricallyIntegral ((C k) ↘ S) := henselGeometricallyIntegral k
  have : HenselianLocalRing T := Henselization.henselianLocalRing (maximalIdeal R)
  have : IsNoetherianRing T := Henselization.isNoetherianRing (maximalIdeal R)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : PerfectField (ResidueField T) := PerfectField.of_ringEquiv modularThreeHenselResidueFieldIso.symm
  obtain ⟨j, hj, hjS⟩ := densityModularThree_exists_finite_map k
  have hpb : IsPullback (pullback.snd densityThreeHenselBase (densityModularThreeStructure k))
      ((C k) ↘ S) ((densityModularThreeModel k) ↘ Spec (.of R)) densityThreeHenselBase :=
    (IsPullback.of_hasPullback densityThreeHenselBase (densityModularThreeStructure k)).flip
  obtain ⟨i, hi, hiS⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hpb j
  obtain ⟨a, ha⟩ := exists_densityModularThreeHensel_section k
  exact exists_picardScheme_abelianScheme_and_properAbel_over_henselian_perfectResidue i a ha

set_option backward.isDefEq.respectTransparency false in
/-- The canonical degree-zero Picard scheme of the actual Henselian
modular model is proper and geometrically integral. -/
theorem exists_densityModularThreeHensel_picardComponentZero (k : ℕ) :
    ∃ h₀ : HasPicardComponent (f k) 0, letI := h₀
      IsProper (picardComponent (f k) 0).hom ∧
        GeometricallyIntegral (picardComponent (f k) 0).hom := by
  obtain ⟨_, J, ⟨r⟩, _⟩ := exists_densityModularThreeHenselPicard_and_properAbel k
  let h₀ : HasPicardComponent (f k) 0 := r.isRepresentable
  let : HasPicardComponent (f k) 0 := h₀
  let i := (picardComponentRepresentableBy (f k) 0).uniqueUpToIso r
  have : IsIso i.hom.left := (Over.forget S).map_isIso i.hom
  have : GeometricallyIntegral J.toOver.hom := Smooth.geometricallyIntegral _
  refine ⟨h₀, ?_, ?_⟩
  · rw [← Over.w i.hom]
    infer_instance
  · rw [← Over.w i.hom]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- At the paper's gonality threshold, the Abel map on the Henselian
model is a closed immersion over the entire DVR. -/
theorem isClosedImmersion_densityModularThreeHenselAbel
    (k d : ℕ) (hd : 96 * d < 684 * (3 * 4 ^ k))
    [HasPicardScheme (f k)] {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor (f k) d).toFunctor.RepresentableBy H)
    [IsProper (effectiveDivisorAbelMorphism (f k) r).left] :
    IsClosedImmersion (effectiveDivisorAbelMorphism (f k) r).left := by
  apply isClosedImmersion_proper_effectiveDivisorAbelMorphism_of_degree_lt_geometricGonality (f k) r
  intro K _ _ g
  let q := pullback.snd (f k) g
  let p := pullback.fst (g ≫ densityThreeHenselBase) (densityModularThreeStructure k)
  let i := pullbackSymmetry (f k) g ≪≫
    pullbackRightPullbackFstIso densityThreeHenselBase (densityModularThreeStructure k) g
  have hi : i.hom ≫ p = q := by simp [i, p, q]
  have : GeometricallyIntegral p := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (g ≫ densityThreeHenselBase) (densityModularThreeStructure k)).flip
    (densityModularThreeStructure_good k).2.2
  have hgon := densityModularThree_degree_lt_gonality_of_fieldPoint k d hd
    (g ≫ densityThreeHenselBase)
  have heq : fieldMorphismGonality q = fieldMorphismGonality p :=
    fieldMorphismGonality_eq_of_isoOver i hi
  change d < fieldMorphismGonality q
  exact heq.symm ▸ hgon

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The canonical neutral and full Picard schemes of the Henselian
modular family work with any proper degree-divisor representative. -/
theorem exists_densityModularThreeHensel_picardAndClosedAbel (k : ℕ) :
    ∃ (h₀ : HasPicardComponent (f k) 0) (hP : HasPicardScheme (f k)),
      letI := h₀
      letI := hP
      IsProper (picardComponent (f k) 0).hom ∧
        GeometricallyIntegral (picardComponent (f k) 0).hom ∧
        IsSeparated (picardScheme (f k)).hom ∧
        IsClosedImmersion (picardComponentι (f k) 0).left ∧
        IsOpenImmersion (picardComponentι (f k) 0).left ∧
        ∀ (d : ℕ) {H : Over S},
          IsProper H.hom →
          (r : (relativeEffectiveCartierDegreeSubfunctor (f k) d).toFunctor.RepresentableBy H) →
          96 * d < 684 * (3 * 4 ^ k) →
          IsClosedImmersion (effectiveDivisorAbelMorphism (f k) r).left := by
  obtain ⟨h₀, hPr, hInt⟩ := exists_densityModularThreeHensel_picardComponentZero k
  let : HasPicardComponent (f k) 0 := h₀
  let : (densityModularThreeModel k).Over (Spec (.of R)) := ⟨densityModularThreeStructure k⟩
  let : (C k).Over S := ⟨f k⟩
  have : IsProper ((C k) ↘ S) := henselProper k
  have : SmoothOfRelativeDimension 1 ((C k) ↘ S) := henselSmooth k
  have : GeometricallyIntegral ((C k) ↘ S) := henselGeometricallyIntegral k
  have : IsNoetherianRing T := Henselization.isNoetherianRing (maximalIdeal R)
  obtain ⟨j, hj, hjS⟩ := densityModularThree_exists_finite_map k
  have hpb : IsPullback (pullback.snd densityThreeHenselBase (densityModularThreeStructure k))
      ((C k) ↘ S) ((densityModularThreeModel k) ↘ Spec (.of R)) densityThreeHenselBase :=
    (IsPullback.of_hasPullback densityThreeHenselBase (densityModularThreeStructure k)).flip
  obtain ⟨i, hi, hiS⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hpb j
  obtain ⟨a, ha⟩ := exists_densityModularThreeHensel_section k
  let : ∀ m : ℤ, HasPicardComponent ((C k) ↘ S) m :=
    fun m ↦ hasPicardComponent_of_section (f k) a ha m
  let hP : HasPicardScheme (f k) := hasPicardScheme_of_represented_degree_components i
  let : HasPicardScheme (f k) := hP
  let : HasPicardScheme ((C k) ↘ S) := hP
  have : IsProper (picardComponent ((C k) ↘ S) 0).hom := hPr
  have hSep : IsSeparated (picardScheme (f k)).hom := isSeparated_picardScheme_of_proper_neutral i
  refine ⟨h₀, hP, hPr, hInt, hSep, ?_, ?_, ?_⟩
  · exact isClosedImmersion_picardComponentι_of_finite_to_projectiveLine i 0
  · exact isOpenImmersion_picardComponentι_of_finite_to_projectiveLine i 0
  · intro d H hH r hd
    let β := effectiveDivisorAbelMorphism (f k) r
    have : IsProper (β.left ≫ (picardScheme (f k)).hom) := Over.w β ▸ hH
    have : IsProper β.left := IsProper.of_comp β.left (picardScheme (f k)).hom
    exact isClosedImmersion_densityModularThreeHenselAbel k d hd r

#print axioms exists_densityModularThreeHenselPicard_and_properAbel
#print axioms exists_densityModularThreeHensel_picardComponentZero
#print axioms isClosedImmersion_densityModularThreeHenselAbel
#print axioms exists_densityModularThreeHensel_picardAndClosedAbel

end
end GonalityDensity
