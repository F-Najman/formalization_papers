import DensityCubeAbelianProjectivity
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-! # The image of an actual product chart is the intersection of inverse images -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Range

variable {S X Y X' Y' : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} {f' : X' ⟶ S} {g' : Y' ⟶ S}
    (i : X ⟶ X') (j : Y ⟶ Y') (hi : i ≫ f' = f) (hj : j ≫ g' = g)

private theorem isPullback_cubeProductMap_id_snd :
    IsPullback (cubeProductMap (𝟙 X') j (Category.id_comp f') hj) (pullback.snd f' g)
      (pullback.snd f' g') j := by
  have h := isPullback_cubeBaseChangeMap f' j hj
  refine h.of_iso (pullbackSymmetry g f') (pullbackSymmetry g' f') (.refl _) (.refl _)
    ?_ ?_ ?_ ?_
  · apply pullback.hom_ext <;>
      simp [pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  · simp [pullbackSymmetry_hom_comp_snd]
  · simp [pullbackSymmetry_hom_comp_snd]
  · simp

/-- The range of the actual map of chosen fibre products is the intersection of the
inverse images of the ranges. In particular this describes product opens. -/
theorem range_cubeProductMap :
    Set.range (cubeProductMap i j hi hj) = (pullback.fst f' g') ⁻¹' Set.range i ∩
      (pullback.snd f' g') ⁻¹' Set.range j := by
  let u := cubeBaseChangeMap g i hi
  let v := cubeProductMap (𝟙 X') j (Category.id_comp f') hj
  have hu := Scheme.Pullback.range_fst_of_isPullback (isPullback_cubeBaseChangeMap g i hi)
  have hv := Scheme.Pullback.range_fst_of_isPullback (isPullback_cubeProductMap_id_snd (f' := f') j hj)
  have hF : v ≫ pullback.fst f' g' = pullback.fst f' g := by simp [v]
  have hcomp : cubeProductMap i j hi hj = u ≫ v := by
    apply pullback.hom_ext <;> simp [u, v]
  rw [hcomp]
  change Set.range (⇑v ∘ ⇑u) = _
  rw [Set.range_comp]
  rw [hu]
  have hp : (pullback.fst f' g) ⁻¹' Set.range i =
      v ⁻¹' ((pullback.fst f' g') ⁻¹' Set.range i) := by
    exact (congrArg (fun f : pullback f' g ⟶ X' ↦ f ⁻¹' Set.range i) hF).symm
  rw [hp, Set.image_preimage_eq_inter_range, hv]

end Range

section TensorChart

open scoped TensorProduct

variable {X Y : Scheme.{u}} {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra C A] [Algebra C B]
    {f : X ⟶ Spec (.of C)} {g : Y ⟶ Spec (.of C)}
    {i : Spec (.of A) ⟶ X} {j : Spec (.of B) ⟶ Y}
    (hi : Spec.algebraMap C A ≫ 𝟙 _ = i ≫ f)
    (hj : Spec.algebraMap C B ≫ 𝟙 _ = j ≫ g)

local notation "tChart" => tensorProductChart (IsPullback.of_hasPullback f g) hi hj

/-- For the chosen tensor-product affine chart, the range is exactly the product box of
the two original affine charts. -/
theorem range_tensorProductChart_of_hasPullback :
    Set.range (tChart) = (pullback.fst f g) ⁻¹' Set.range i ∩ (pullback.snd f g) ⁻¹' Set.range j := by
  have h₁ : i ≫ f = Spec.algebraMap C A :=
    hi.symm.trans (Category.comp_id _)
  have h₂ : j ≫ g = Spec.algebraMap C B :=
    hj.symm.trans (Category.comp_id _)
  let e := pullbackSpecIso C A B
  have hcomp : (tChart) = e.inv ≫ cubeProductMap i j h₁ h₂ := by
    apply pullback.hom_ext
    · rw [tensorProductChart_fst, Category.assoc, cubeProductMap_fst, ← Category.assoc]
      apply congrArg (· ≫ i)
      exact (pullbackSpecIso_inv_fst C A B).symm
    · rw [tensorProductChart_snd, Category.assoc, cubeProductMap_snd, ← Category.assoc]
      apply congrArg (· ≫ j)
      exact (pullbackSpecIso_inv_snd C A B).symm
  rw [hcomp]
  change Set.range (⇑(cubeProductMap i j h₁ h₂) ∘ ⇑e.inv) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr e.inv.surjective, Set.image_univ, range_cubeProductMap]

end TensorChart

#print axioms range_cubeProductMap
#print axioms range_tensorProductChart_of_hasPullback

end
end GonalityDensity
