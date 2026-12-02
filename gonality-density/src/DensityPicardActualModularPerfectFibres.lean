import DensityPicardPerfectFieldDescent
import DensityPicardArithmeticPointed
import DensityPicardClosedAbelToNeutral
import ModularCanonicalThreeAbel
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Arithmetic Picard and Abel models on the actual modular field fibres

A perfect-field-valued point of the arithmetic base has its own
represented degree-zero Picard functor. The arithmetic Tate section
gives the full Picard scheme and proper Abel morphisms on that fibre.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel
open GonalitySpecialization

namespace GonalityDensity

noncomputable section

local notation "R" => modularThreeDVR
local notation "S" => Spec (CommRingCat.of modularThreeDVR)

private instance modularThreeProper (k : ℕ) : IsProper (densityModularThreeStructure k) :=
  (densityModularThreeStructure_good k).2.1

private instance modularThreeSmooth (k : ℕ) : SmoothOfRelativeDimension 1 (densityModularThreeStructure k) :=
  (densityModularThreeStructure_good k).1

private instance modularThreeGeometricallyIntegral (k : ℕ) :
    GeometricallyIntegral (densityModularThreeStructure k) :=
  (densityModularThreeStructure_good k).2.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- The actual field fibre has its full Picard scheme, degree-zero
abelian scheme, and proper Abel maps. These are defined over the field
itself and compatible with further base change. -/
theorem exists_densityModularThreeFibre_picard_and_properAbel
    (k : ℕ) {K : Type} [Field K] [PerfectField K] (v : Spec (.of K) ⟶ S) :
    let q := pullback.fst v (densityModularThreeStructure k)
    ∃ (hP : HasPicardScheme q) (J : AbelianScheme (Spec (.of K))),
      Nonempty ((relativePicardDegreeFppfSubfunctor q 0).toFunctor.RepresentableBy J.toOver) ∧
      ∀ n : ℕ, letI := hP
        ∃ (H : Over (Spec (.of K)))
          (r : (relativeEffectiveCartierDegreeSubfunctor q n).toFunctor.RepresentableBy H),
          IsProper (effectiveDivisorAbelMorphism q r).left ∧
          ∀ {T : Scheme} (g : T ⟶ Spec (.of K)),
            effectiveDivisorAbelMorphism (pullback.fst g q) (relativeDivisorBaseChangeRepresentableBy q g r) ≫
              (picardSchemeBaseChangeIso q g).hom =
                (Over.pullback g).map (effectiveDivisorAbelMorphism q r) := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective v
  let : Algebra R K := a.hom.toAlgebra
  let v := Spec.algebraMap R K
  let C := densityModularThreeModel k
  let : C.Over S := ⟨densityModularThreeStructure k⟩
  let p := C ↘ S
  let Y := pullback v p
  let : Y.Over (Spec (.of K)) := ⟨pullback.fst v p⟩
  let q := Y ↘ Spec (.of K)
  have hp : IsPullback (pullback.snd v p) q p v := (IsPullback.of_hasPullback v p).flip
  have : IsProper (C ↘ S) := modularThreeProper k
  have : SmoothOfRelativeDimension 1 (C ↘ S) := modularThreeSmooth k
  have : GeometricallyIntegral (C ↘ S) := modularThreeGeometricallyIntegral k
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hp inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hp inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hp inferInstance
  obtain ⟨j, hj, hjo⟩ := densityModularThree_exists_finite_map k
  obtain ⟨i, hi, hio⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hp j
  obtain ⟨J, ⟨r⟩⟩ := exists_picardComponentZeroAbelianScheme_over_perfectField i
  let : HasPicardComponent (Y ↘ Spec (.of K)) 0 := r.isRepresentable
  let e := (picardComponentRepresentableBy q 0).uniqueUpToIso r
  have : IsIso e.hom.left := (Over.forget (Spec (.of K))).map_isIso e.hom
  have : IsProper (picardComponent (Y ↘ Spec (.of K)) 0).hom := by
    rw [← Over.w e.hom]
    infer_instance
  let σ := densityModularThreePicardSection k
  have hσ : σ ≫ p = 𝟙 S := densityModularThreePicardSection_comp k
  let t := (pullback.lift (𝟙 (Spec (.of K))) (v ≫ σ) (by simp [hσ]) : Spec (.of K) ⟶ Y)
  have ht : t ≫ q = 𝟙 _ := pullback.lift_fst _ _ _
  let : ∀ n : ℤ, HasPicardComponent (Y ↘ Spec (.of K)) n :=
    fun n ↦ hasPicardComponent_of_section q t ht n
  let hFull := hasPicardScheme_of_represented_degree_components i
  let : HasPicardScheme q := hFull
  refine ⟨hFull, J, ⟨r⟩, ?_⟩
  intro n
  obtain ⟨H, ⟨rH⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine i n
  exact ⟨H, rH, isProper_effectiveDivisorAbelMorphism_of_pointed i t ht n rH,
    fun g ↦ effectiveDivisorAbelMorphism_baseChange q g rH⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1750000 in
/-- A perfect field fibre has canonical proper neutral Picard and a
closed Abel map for any proper divisor representative below the gonality
threshold. The generic rational fibre uses this statement over `ℚ`. -/
theorem exists_densityModularThreeFibre_picardAndClosedAbel
    (k : ℕ) {K : Type} [Field K] [PerfectField K] (v : Spec (.of K) ⟶ S) :
    let q := pullback.fst v (densityModularThreeStructure k)
    ∃ (h₀ : HasPicardComponent q 0) (hP : HasPicardScheme q),
      letI := h₀
      letI := hP
      IsProper (picardComponent q 0).hom ∧
        GeometricallyIntegral (picardComponent q 0).hom ∧
        IsSeparated (picardScheme q).hom ∧
        IsClosedImmersion (picardComponentι q 0).left ∧
        IsOpenImmersion (picardComponentι q 0).left ∧
        ∀ (d : ℕ) {H : Over (Spec (.of K))}, IsProper H.hom →
          (r : (relativeEffectiveCartierDegreeSubfunctor q d).toFunctor.RepresentableBy H) →
          96 * d < 684 * (3 * 4 ^ k) →
          IsClosedImmersion (effectiveDivisorAbelMorphism q r).left := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective v
  let : Algebra R K := a.hom.toAlgebra
  let v := Spec.algebraMap R K
  let C := densityModularThreeModel k
  let : C.Over S := ⟨densityModularThreeStructure k⟩
  let p := C ↘ S
  let Y := pullback v p
  let : Y.Over (Spec (.of K)) := ⟨pullback.fst v p⟩
  let q := Y ↘ Spec (.of K)
  have hp : IsPullback (pullback.snd v p) q p v := (IsPullback.of_hasPullback v p).flip
  have : IsProper p := modularThreeProper k
  have : SmoothOfRelativeDimension 1 p := modularThreeSmooth k
  have : GeometricallyIntegral p := modularThreeGeometricallyIntegral k
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hp inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hp inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hp inferInstance
  obtain ⟨j, hj, hjo⟩ := densityModularThree_exists_finite_map k
  obtain ⟨i, hi, hio⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hp j
  obtain ⟨J, ⟨r⟩⟩ := exists_picardComponentZeroAbelianScheme_over_perfectField i
  let h₀ : HasPicardComponent (Y ↘ Spec (.of K)) 0 := r.isRepresentable
  let : HasPicardComponent (Y ↘ Spec (.of K)) 0 := h₀
  let e := (picardComponentRepresentableBy q 0).uniqueUpToIso r
  have : IsIso e.hom.left := (Over.forget (Spec (.of K))).map_isIso e.hom
  have : GeometricallyIntegral J.toOver.hom := Smooth.geometricallyIntegral _
  have hPr : IsProper (picardComponent (Y ↘ Spec (.of K)) 0).hom := by
    rw [← Over.w e.hom]
    infer_instance
  have hInt : GeometricallyIntegral (picardComponent (Y ↘ Spec (.of K)) 0).hom := by
    rw [← Over.w e.hom]
    infer_instance
  let σ := densityModularThreePicardSection k
  have hσ : σ ≫ p = 𝟙 S := densityModularThreePicardSection_comp k
  let t := (pullback.lift (𝟙 (Spec (.of K))) (v ≫ σ) (by simp [hσ]) : Spec (.of K) ⟶ Y)
  have ht : t ≫ q = 𝟙 _ := pullback.lift_fst _ _ _
  let : ∀ n : ℤ, HasPicardComponent (Y ↘ Spec (.of K)) n :=
    fun n ↦ hasPicardComponent_of_section q t ht n
  let hP : HasPicardScheme (Y ↘ Spec (.of K)) := hasPicardScheme_of_represented_degree_components i
  let : HasPicardScheme (Y ↘ Spec (.of K)) := hP
  have hSep : IsSeparated (picardScheme q).hom := isSeparated_picardScheme_of_proper_neutral i
  refine ⟨h₀, hP, hPr, hInt, hSep, ?_, ?_, ?_⟩
  · exact isClosedImmersion_picardComponentι_of_finite_to_projectiveLine i 0
  · exact isOpenImmersion_picardComponentι_of_finite_to_projectiveLine i 0
  · intro d H hH rH hd
    have : IsProper H.hom := hH
    apply isClosedImmersion_effectiveDivisorAbelMorphism_of_geometricFieldGonality q rH
    intro Ω _ _ w
    let e := pullbackRightPullbackFstIso v p w
    have he : e.hom ≫ pullback.fst (w ≫ v) p = pullback.fst w q := by
      change e.hom ≫ pullback.fst (w ≫ v) p = pullback.fst w (pullback.fst v p)
      simp [e]
    rw [fieldMorphismGonality_eq_of_isoOver e he]
    exact densityModularThree_degree_lt_gonality_of_fieldPoint k d hd (w ≫ v)

#print axioms exists_densityModularThreeFibre_picard_and_properAbel
#print axioms exists_densityModularThreeFibre_picardAndClosedAbel

end
end GonalityDensity
