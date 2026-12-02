import DensityPicardTranslatedAtlas

/-!
# Base change of the translated open cover on the divisor scheme

The union of nonspecial loci on the genus-degree divisor scheme commutes
with pullback in both the base and its chosen divisor sections.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {S : Scheme.{u}} (H : Over S)

/-- The base change of the divisor scheme to a test scheme, retaining
its structure morphism to the original base. -/
abbrev atlasDivisorTest (T : Over S) : Over S :=
  (Over.map H.hom).obj ((Over.pullback H.hom).obj T)

/-- Projection from the pulled-back divisor scheme to the original base test. -/
abbrev atlasBaseProjection (T : Over S) : atlasDivisorTest H T ⟶ T :=
  (Over.mapPullbackAdj H.hom).counit.app T

/-- Projection from the pulled-back divisor scheme to the original divisor scheme. -/
abbrev atlasDivisorProjection (T : Over S) : atlasDivisorTest H T ⟶ H :=
  Over.homMk (pullback.snd T.hom H.hom) rfl

/-- The transition of pulled-back divisor schemes along a morphism of bases. -/
abbrev atlasDivisorTransition {T V : Over S} (a : V ⟶ T) :
    atlasDivisorTest H V ⟶ atlasDivisorTest H T :=
  (Over.map H.hom).map ((Over.pullback H.hom).map a)

@[simp]
theorem atlasDivisorTransition_comp_divisorProjection {T V : Over S} (a : V ⟶ T) :
    atlasDivisorTransition H a ≫ atlasDivisorProjection H T = atlasDivisorProjection H V :=
  Over.OverMorphism.ext (Over.w ((Over.pullback H.hom).map a))

@[reassoc]
theorem atlasDivisorTransition_comp_baseProjection {T V : Over S} (a : V ⟶ T) :
    atlasDivisorTransition H a ≫ atlasBaseProjection H T =
      atlasBaseProjection H V ≫ a :=
  (Over.mapPullbackAdj H.hom).counit.naturality a

section Picard

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "Pic" => relativePicardFppfSheaf f

/-- The class attached to a morphism to the relative effective divisor
scheme, in the Picard sheaf for the original base. -/
abbrev atlasDivisorClass {T : Over S} (a : T ⟶ H) : (Pic).obj.obj (op T) :=
  effectiveDivisorPicardClass f (r.homEquiv a)

omit [IsNoetherianRing R] [GeometricallyIntegral (C ↘ Spec (.of R))] in
@[simp]
theorem atlasDivisorClass_map {T V : Over S} (a : V ⟶ T) (j : T ⟶ H) :
    (Pic).obj.map a.op (atlasDivisorClass r j) = atlasDivisorClass r (a ≫ j) := by
  change (Pic).obj.map a.op (effectiveDivisorPicardClass f (r.homEquiv j)) =
    effectiveDivisorPicardClass f (r.homEquiv (a ≫ j))
  rw [effectiveDivisorPicardClass_map, r.homEquiv_comp]

/-- The degree-genus class testing a translated chart on the pulled-back
proper divisor scheme. -/
def translatedAtlasTestClass (T : Over S) (D E : T ⟶ H) :
    (Pic).obj.obj (op (atlasDivisorTest H T)) :=
  atlasDivisorClass r (atlasDivisorProjection H T) -
    atlasDivisorClass r (atlasBaseProjection H T ≫ D) +
    atlasDivisorClass r (atlasBaseProjection H T ≫ E)

set_option backward.isDefEq.respectTransparency false in
omit [IsNoetherianRing R] [GeometricallyIntegral (C ↘ Spec (.of R))] in
theorem translatedAtlasTestClass_map {T V : Over S} (a : V ⟶ T) (D E : T ⟶ H) :
    (Pic).obj.map (atlasDivisorTransition H a).op (translatedAtlasTestClass r T D E) =
      translatedAtlasTestClass r V (a ≫ D) (a ≫ E) := by
  simp only [translatedAtlasTestClass, map_add, map_sub, atlasDivisorClass_map,
    atlasDivisorTransition_comp_divisorProjection, atlasDivisorTransition_comp_baseProjection_assoc]

/-- The union of nonspecial charts tested on the proper divisor scheme.
The section at `none` translates its universal divisor to degree zero. -/
def translatedAtlasCoverOpen {ι : Type u} (hd : ∀ x : S, residueFibreGenus f x = d)
    (T : Over S) (t : ∀ _ : Option ι, T ⟶ H) : (atlasDivisorTest H T).left.Opens :=
  ⨆ i, nonspecialPicardClassOpen π r hd (translatedAtlasTestClass r T (t none) (t (some i)))

set_option backward.isDefEq.respectTransparency false in
/-- The entire union of translated charts is compatible with every
morphism of base tests. -/
theorem translatedAtlasCoverOpen_preimage {ι : Type u}
    (hd : ∀ x : S, residueFibreGenus f x = d) {T V : Over S}
    (a : V ⟶ T) (t : ∀ _ : Option ι, T ⟶ H) :
    translatedAtlasCoverOpen π r hd V (fun i ↦ a ≫ t i) =
      (atlasDivisorTransition H a).left ⁻¹ᵁ translatedAtlasCoverOpen π r hd T t := by
  rw [translatedAtlasCoverOpen, translatedAtlasCoverOpen, Scheme.Hom.preimage_iSup]
  congr 1
  funext i
  rw [← translatedAtlasTestClass_map, nonspecialPicardClassOpen_preimage]

#print axioms atlasDivisorTransition_comp_baseProjection
#print axioms atlasDivisorClass_map
#print axioms translatedAtlasTestClass_map
#print axioms translatedAtlasCoverOpen_preimage

end Picard

end
end GonalityDensity
