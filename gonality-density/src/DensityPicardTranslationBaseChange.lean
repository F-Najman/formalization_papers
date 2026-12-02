import DensityAbelSpecialization
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-! # Translation and projection after base change of a group scheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti

namespace GonalityDensity

universe u

noncomputable section

set_option maxHeartbeats 1200000

set_option backward.isDefEq.respectTransparency false in
/-- A point translated over the extended base projects to the projection
of the original point translated by the corresponding ground section. -/
theorem baseChangedPoint_comp_leftTranslation_fst
    {S T : Scheme.{u}} (s : T ⟶ S) (G : Grp (Over S))
    (a : 𝟙_ (Over S) ⟶ G.X) {B : Over T}
    (b : B ⟶ ((Over.pullback s).mapGrp.obj G).X)
    (x : 𝟙_ (Over T) ⟶ ((Over.pullback s).mapGrp.obj G).X)
    (hx : x.left ≫ pullback.fst G.X.hom s = s ≫ a.left) :
    (b ≫ (leftTranslation x).hom).left ≫ pullback.fst G.X.hom s =
      b.left ≫ pullback.fst G.X.hom s ≫ (leftTranslation a).hom.left := by
  let E := GroupScheme.baseChangePointMulEquiv s G B
  have hE :
      E (toUnit B ≫ x) = toUnit ((Over.map s).obj B) ≫ a := by
    apply Over.OverMorphism.ext
    rw [GroupScheme.baseChangePointMulEquiv_apply_left, Over.comp_left, Category.assoc, hx]
    rfl
  have hMul :
      E (b ≫ (leftTranslation x).hom) = E b ≫ (leftTranslation a).hom := by
    rw [comp_leftTranslation_hom, map_mul, hE, comp_leftTranslation_hom]
  have hLeft := congrArg (fun p : (Over.map s).obj B ⟶ G.X ↦ p.left) hMul
  simpa only [E, GroupScheme.baseChangePointMulEquiv_apply_left, Over.comp_left,
    Category.assoc] using hLeft

set_option backward.isDefEq.respectTransparency false in
/-- Containment of a translated geometric image in a base-changed image
projects to containment in the corresponding ground-field image. -/
theorem range_comp_translatedPoint_subset_ground_image
    {S T : Scheme.{u}} (s : T ⟶ S) (P : Grp (Over S)) {H : Over S} (β : H ⟶ P.X)
    (a : 𝟙_ (Over S) ⟶ P.X) {B : Over T}
    (b : B ⟶ ((Over.pullback s).mapGrp.obj P).X)
    (x : 𝟙_ (Over T) ⟶ ((Over.pullback s).mapGrp.obj P).X)
    (hx : x.left ≫ pullback.fst P.X.hom s = s ≫ a.left)
    (h : Set.range (b ≫ (leftTranslation x).hom).left ⊆ Set.range ((Over.pullback s).map β).left) :
    Set.range (b.left ≫ pullback.fst P.X.hom s ≫ (leftTranslation a).hom.left) ⊆
      Set.range β.left := by
  rw [← baseChangedPoint_comp_leftTranslation_fst s P a b x hx]
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := h (Set.mem_range_self y)
  refine ⟨pullback.fst H.hom s z, ?_⟩
  change (pullback.fst H.hom s ≫ β.left) z =
    ((b ≫ (leftTranslation x).hom).left ≫ pullback.fst P.X.hom s) y
  have hProjection : ((Over.pullback s).map β).left ≫ pullback.fst P.X.hom s =
      pullback.fst H.hom s ≫ β.left := by
    simp [Over.pullback_map_left]
  rw [← hProjection]
  exact congrArg (pullback.fst P.X.hom s) hz

#print axioms baseChangedPoint_comp_leftTranslation_fst
#print axioms range_comp_translatedPoint_subset_ground_image

end
end GonalityDensity
