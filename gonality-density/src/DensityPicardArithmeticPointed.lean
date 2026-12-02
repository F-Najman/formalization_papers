import DensityPicardEtaleAbelianScheme
import DensityPicardUniversalConstants
import DensityPicardEffectiveDescent
import ModularCanonicalThreeTateSection
import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms

/-!
# The arithmetic modular Picard functor with its actual section

The arithmetic modular curve has a section over the localization at
three. Rigidification along this section has no automorphisms on any
test. Representing degree zero over this base suffices to obtain the full
relative Picard, the abelian scheme, and its proper Abel morphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel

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

/-- A section of the actual arithmetic modular curve supplied by its
Laurent Tate marking. -/
def densityModularThreePicardSection (k : ℕ) : S ⟶ densityModularThreeModel k :=
  (exists_densityModularThree_section k).choose

theorem densityModularThreePicardSection_comp (k : ℕ) :
    densityModularThreePicardSection k ≫ densityModularThreeStructure k = 𝟙 S :=
  (exists_densityModularThree_section k).choose_spec

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Rigidified line bundles on every base change of the arithmetic
modular curve have trivial rigidified automorphism groups. -/
theorem rigidifiedLineBundle_arithmeticModular_autSubgroup_eq_bot
    (k : ℕ) (T : Over S)
    (L : RigidifiedLineBundle (baseChangeSection (densityModularThreeStructure k)
      (densityModularThreePicardSection k) (densityModularThreePicardSection_comp k) T)) :
    L.autSubgroup = ⊥ := by
  let : (densityModularThreeModel k).Over S := ⟨densityModularThreeStructure k⟩
  let f := densityModularThreeStructure k
  have : IsProper (densityModularThreeModel k ↘ S) := modularThreeProper k
  have : SmoothOfRelativeDimension 1 (densityModularThreeModel k ↘ S) := modularThreeSmooth k
  have : GeometricallyIntegral (densityModularThreeModel k ↘ S) :=
    modularThreeGeometricallyIntegral k
  obtain ⟨j, hj, hjS⟩ := densityModularThree_exists_finite_map k
  have h := isIso_app_of_baseChange_of_finite_to_projectiveLine j
    ((IsPullback.of_hasPullback T.hom f).flip) ⊤
  exact L.autSubgroup_eq_bot_of_comp_eq_id
    (baseChangeSection_fst f (densityModularThreePicardSection k)
      (densityModularThreePicardSection_comp k) T)
    ((ConcreteCategory.isIso_iff_bijective _).mp h).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- If degree zero has an arithmetic representative, the actual section
and the marked étale model supply the full arithmetic Picard scheme, its
proper smooth degree-zero group, and every proper Abel morphism. -/
theorem exists_densityModularThreePicard_and_properAbel_of_degreeZeroRepresentability
    (k : ℕ) [HasPicardComponent (densityModularThreeStructure k) 0] :
    let f := densityModularThreeStructure k
    ∃ (hP : HasPicardScheme f) (J : AbelianScheme S),
      Nonempty ((relativePicardDegreeFppfSubfunctor f 0).toFunctor.RepresentableBy J.toOver) ∧
      ∀ n : ℕ, letI := hP
        ∃ (H : Over S) (r : (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy H),
          IsProper (effectiveDivisorAbelMorphism f r).left ∧
          ∀ {T : Scheme} (g : T ⟶ S),
            effectiveDivisorAbelMorphism (pullback.fst g f) (relativeDivisorBaseChangeRepresentableBy f g r) ≫
              (picardSchemeBaseChangeIso f g).hom =
                (Over.pullback g).map (effectiveDivisorAbelMorphism f r) := by
  let f := densityModularThreeStructure k
  let : (densityModularThreeModel k).Over S := ⟨f⟩
  have : IsProper (densityModularThreeModel k ↘ S) := modularThreeProper k
  have : SmoothOfRelativeDimension 1 (densityModularThreeModel k ↘ S) := modularThreeSmooth k
  have : GeometricallyIntegral (densityModularThreeModel k ↘ S) :=
    modularThreeGeometricallyIntegral k
  have : HasPicardComponent (densityModularThreeModel k ↘ S) 0 :=
    inferInstanceAs (HasPicardComponent (densityModularThreeStructure k) 0)
  obtain ⟨B, _, _, hEt, hsurj, _, hPic, J, ⟨rJ⟩, _, _⟩ :=
    exists_densityModularThreePicard_and_properAbel_at_etaleStage k
  let b := Spec.algebraMap R B
  let r := picardComponentRepresentableBy f 0
  let i := ((Over.mapPullbackAdj b).representableByComp r).uniqueUpToIso rJ
  have : Module.Flat R B := inferInstance
  have : Flat b := inferInstanceAs (Flat (Spec.algebraMap R B))
  have : QuasiCompact b := inferInstanceAs (QuasiCompact (Spec.algebraMap R B))
  obtain ⟨hProp, hSm, hGeom⟩ := proper_smooth_geometricallyConnected_of_isIso_after_fpqc b i.hom
  have hProper : IsProper (picardComponent (densityModularThreeModel k ↘ S) 0).hom := hProp
  let G : AbelianScheme S :=
    ⟨picardComponent f 0, inferInstance, hProp, hSm, hGeom⟩
  let a := densityModularThreePicardSection k
  have ha : a ≫ f = 𝟙 S := densityModularThreePicardSection_comp k
  let : ∀ i : ℤ, HasPicardComponent (densityModularThreeModel k ↘ S) i :=
    fun n ↦ hasPicardComponent_of_section f a ha n
  obtain ⟨j, hj, hjS⟩ := densityModularThree_exists_finite_map k
  let hFull := hasPicardScheme_of_represented_degree_components j
  let : HasPicardScheme f := hFull
  let : HasPicardScheme (densityModularThreeModel k ↘ S) := hFull
  refine ⟨hFull, G, ⟨r⟩, ?_⟩
  intro n
  obtain ⟨H, ⟨rH⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine j n
  exact ⟨H, rH, isProper_effectiveDivisorAbelMorphism_of_pointed j a ha n rH,
    fun g ↦ effectiveDivisorAbelMorphism_baseChange f g rH⟩

#print axioms densityModularThreePicardSection
#print axioms rigidifiedLineBundle_arithmeticModular_autSubgroup_eq_bot
#print axioms exists_densityModularThreePicard_and_properAbel_of_degreeZeroRepresentability

end
end GonalityDensity
