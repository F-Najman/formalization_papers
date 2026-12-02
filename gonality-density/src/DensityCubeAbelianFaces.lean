import DensityCubeProjective
import DensityMordellLangWeightedLineBundle

/-! # The geometric faces are the actual identity faces of the abelian group product -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k] (A : AbelianVariety k)

local notation "G" => A.toOver
local notation "S" => Spec (CommRingCat.of k)
local notation "Q" => G ⊗ G
local notation "T" => G ⊗ (G ⊗ G)
local notation "C" => (G ⊗ G) ⊗ G
local notation "f" => (G).hom
local notation "q" => (Q).hom
local notation "F" => pullback.fst (f) (f)
local notation "D" => pullback.snd (f) (f)
local notation "z" => A.zeroSection
local notation "hz" => A.zeroSection_comp_toOver_hom
local notation "H" => IsPullback.of_hasPullback (f) (f)

/-- The scheme isomorphism from the left-associated cube used in the cohomology argument
to the right-associated cube used in the abelian group law. -/
abbrev abelianCubeAssociator : (C).left ≅ (T).left :=
  (Over.forget (S)).mapIso (α_ (G) (G) (G))

/-- In the left-associated cube, this face fixes the middle coordinate at the identity. -/
abbrev abelianCubeGeometricMiddle : (Q).left ⟶ (C).left :=
  cubeBaseChangeMap (f) (faceX (H) (z) (hz)) (faceX_pr (H) (z) (hz))

/-- In the left-associated cube, this face fixes the first coordinate at the identity. -/
abbrev abelianCubeGeometricFirst : (Q).left ⟶ (C).left :=
  cubeBaseChangeMap (f) (faceY (H) (z) (hz)) (faceY_pr (H) (z) (hz))

/-- In the left-associated cube, this face fixes the third coordinate at the identity. -/
abbrev abelianCubeGeometricLast : (Q).left ⟶ (C).left :=
  cubeRationalSlice (q) (f) (z) (hz)

private theorem one_abelianHom_left (B : Over (S)) :
    (1 : B ⟶ (G)).left = B.hom ≫ (z) := rfl

private theorem abelianCubeFace_comp_first
    (a b c : (Q) ⟶ (G)) :
    (abelianCubeFace A a b c).left ≫ pullback.fst (f) (q) = a.left := by
  rw [abelianCubeFace, Over.lift_left, pullback.lift_fst]

private theorem abelianCubeFace_comp_middle
    (a b c : (Q) ⟶ (G)) :
    (abelianCubeFace A a b c).left ≫ pullback.snd (f) (q) ≫ (F) = b.left := by
  rw [← Category.assoc, abelianCubeFace, Over.lift_left, pullback.lift_snd,
    Over.lift_left, pullback.lift_fst]

private theorem abelianCubeFace_comp_last
    (a b c : (Q) ⟶ (G)) :
    (abelianCubeFace A a b c).left ≫ pullback.snd (f) (q) ≫ (D) = c.left := by
  rw [← Category.assoc, abelianCubeFace, Over.lift_left, pullback.lift_snd,
    Over.lift_left, pullback.lift_snd]

private theorem abelianCubeRight_hom_ext {D₀ : Scheme.{u}} {u v : D₀ ⟶ (T).left}
    (h₁ : u ≫ pullback.fst (f) (q) = v ≫ pullback.fst (f) (q))
    (h₂ : u ≫ pullback.snd (f) (q) ≫ (F) = v ≫ pullback.snd (f) (q) ≫ (F))
    (h₃ : u ≫ pullback.snd (f) (q) ≫ (D) = v ≫ pullback.snd (f) (q) ≫ (D)) :
    u = v := by
  refine pullback.hom_ext h₁ (pullback.hom_ext ?_ ?_) <;>
    simpa only [Category.assoc] using ‹_›

private theorem abelianCubeAssociator_fst :
    (α_ (G) (G) (G)).hom.left ≫ pullback.fst (f) (q) = pullback.fst (q) (f) ≫ (F) :=
  Over.associator_hom_left_fst (G) (G) (G)

private theorem abelianCubeAssociator_snd_fst :
    (α_ (G) (G) (G)).hom.left ≫ pullback.snd (f) (q) ≫ (F) = pullback.fst (q) (f) ≫ (D) :=
  Over.associator_hom_left_snd_fst (G) (G) (G)

private theorem abelianCubeAssociator_snd_snd :
    (α_ (G) (G) (G)).hom.left ≫ pullback.snd (f) (q) ≫ (D) = pullback.snd (q) (f) :=
  Over.associator_hom_left_snd_snd (G) (G) (G)

set_option maxHeartbeats 2600000 in
/-- Regrouping the left-associated cube carries its middle face to the middle identity face
of the actual abelian group product. -/
theorem abelianCubeGeometricMiddle_comp_associator :
    abelianCubeGeometricMiddle A ≫ (abelianCubeAssociator A).hom =
      (abelianCubeFace A (fst (G) (G)) 1 (snd (G) (G))).left := by
  apply abelianCubeRight_hom_ext A
  · rw [abelianCubeFace_comp_first, Over.fst_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.fst (f) (q) = _
    rw [Category.assoc, abelianCubeAssociator_fst, ← Category.assoc,
      cubeBaseChangeMap_fst, Category.assoc, faceX_fst, Category.comp_id]
  · rw [abelianCubeFace_comp_middle, one_abelianHom_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.snd (f) (q) ≫ (F) = _
    rw [Category.assoc, abelianCubeAssociator_snd_fst, ← Category.assoc,
      cubeBaseChangeMap_fst, Category.assoc, faceX_snd, Over.tensorObj_hom, Category.assoc]
  · rw [abelianCubeFace_comp_last, Over.snd_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.snd (f) (q) ≫ (D) = _
    rw [Category.assoc, abelianCubeAssociator_snd_snd, cubeBaseChangeMap_snd]

set_option maxHeartbeats 2600000 in
/-- Regrouping the left-associated cube carries its first face to the first identity face
of the actual abelian group product. -/
theorem abelianCubeGeometricFirst_comp_associator :
    abelianCubeGeometricFirst A ≫ (abelianCubeAssociator A).hom =
      (abelianCubeFace A 1 (fst (G) (G)) (snd (G) (G))).left := by
  apply abelianCubeRight_hom_ext A
  · rw [abelianCubeFace_comp_first, one_abelianHom_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.fst (f) (q) = _
    rw [Category.assoc, abelianCubeAssociator_fst, ← Category.assoc,
      cubeBaseChangeMap_fst, Category.assoc, faceY_fst, Over.tensorObj_hom]
    simp only [Category.assoc, pullback.condition_assoc]
  · rw [abelianCubeFace_comp_middle, Over.fst_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.snd (f) (q) ≫ (F) = _
    rw [Category.assoc, abelianCubeAssociator_snd_fst, ← Category.assoc,
      cubeBaseChangeMap_fst, Category.assoc, faceY_snd, Category.comp_id]
  · rw [abelianCubeFace_comp_last, Over.snd_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.snd (f) (q) ≫ (D) = _
    rw [Category.assoc, abelianCubeAssociator_snd_snd, cubeBaseChangeMap_snd]

set_option maxHeartbeats 2600000 in
/-- Regrouping the left-associated cube carries the rational slice in the third coordinate
to the last identity face of the actual abelian group product. -/
theorem abelianCubeGeometricLast_comp_associator :
    abelianCubeGeometricLast A ≫ (abelianCubeAssociator A).hom =
      (abelianCubeFace A (fst (G) (G)) (snd (G) (G)) 1).left := by
  have hf : abelianCubeGeometricLast A ≫ pullback.fst (q) (f) = 𝟙 _ :=
    (IsPullback.of_hasPullback (q) (f)).lift_fst _ _ _
  have hs : abelianCubeGeometricLast A ≫ pullback.snd (q) (f) = (q) ≫ (z) :=
    (IsPullback.of_hasPullback (q) (f)).lift_snd _ _ _
  apply abelianCubeRight_hom_ext A
  · rw [abelianCubeFace_comp_first, Over.fst_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.fst (f) (q) = _
    rw [Category.assoc, abelianCubeAssociator_fst, ← Category.assoc, hf, Category.id_comp]
  · rw [abelianCubeFace_comp_middle, Over.snd_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.snd (f) (q) ≫ (F) = _
    rw [Category.assoc, abelianCubeAssociator_snd_fst, ← Category.assoc, hf, Category.id_comp]
  · rw [abelianCubeFace_comp_last, one_abelianHom_left]
    change (_ ≫ (α_ (G) (G) (G)).hom.left) ≫ pullback.snd (f) (q) ≫ (D) = _
    rw [Category.assoc, abelianCubeAssociator_snd_snd, hs]

#print axioms abelianCubeGeometricFirst_comp_associator
#print axioms abelianCubeGeometricMiddle_comp_associator
#print axioms abelianCubeGeometricLast_comp_associator

end
end GonalityDensity
