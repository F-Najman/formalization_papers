import DensityMordellLangAbelianImage
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.CategoryTheory.Monoidal.Grp.Difference
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-! # The difference map on an open group chart -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

private def pairDifferenceIso {D : Type*} [Category D] [CartesianMonoidalCategory D]
    (G : D) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := lift (fst G G) (TauCeti.GrpObj.difference (𝟙 G))
  inv := lift (fst G G) (snd G G * fst G G)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [TauCeti.GrpObj.difference_def, MonObj.comp_mul]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [TauCeti.GrpObj.difference_def, GrpObj.comp_div]

set_option backward.isDefEq.respectTransparency false in
/-- The difference map on an open subscheme of a smooth group scheme is smooth. -/
theorem smooth_difference_of_openImmersion {S : Scheme.{u}} {U A : Over S}
    [GrpObj A] [Smooth A.hom] (j : U ⟶ A) [IsOpenImmersion j.left] :
    Smooth (TauCeti.GrpObj.difference j).left := by
  let E := pairDifferenceIso A
  have hE : IsIso E.hom.left := (Over.forget S).map_isIso E.hom
  have hJ : IsOpenImmersion (j ⊗ₘ j).left :=
    morphismProperty_tensorHom_left @IsOpenImmersion j j inferInstance inferInstance
  have h₀ : Smooth (snd A A).left := inferInstanceAs (Smooth (pullback.snd A.hom A.hom))
  have he : TauCeti.GrpObj.difference j = (j ⊗ₘ j) ≫ E.hom ≫ snd A A := by
    rw [show E.hom ≫ snd A A = TauCeti.GrpObj.difference (𝟙 A) from lift_snd _ _,
      TauCeti.GrpObj.tensorHom_comp_difference, Category.comp_id]
  rw [he, Over.comp_left, Over.comp_left]
  infer_instance

private def liftOverOpenImmersion {S : Scheme.{u}} {U A W : Over S}
    (j : U ⟶ A) [IsOpenImmersion j.left] (p : W ⟶ A)
    (h : Set.range p.left ⊆ Set.range j.left) : W ⟶ U :=
  Over.homMk (IsOpenImmersion.lift j.left p.left h) (by
    rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w p])

private theorem liftOverOpenImmersion_comp {S : Scheme.{u}} {U A W : Over S}
    (j : U ⟶ A) [IsOpenImmersion j.left] (p : W ⟶ A)
    (h : Set.range p.left ⊆ Set.range j.left) : liftOverOpenImmersion j p h ≫ j = p :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- An open meeting every fibre of a geometrically integral group scheme has
surjective difference map onto the group scheme. -/
theorem surjective_difference_of_open_meeting_fibres {S : Scheme.{u}} {U : Over S}
    (A : Grp (Over S)) [GeometricallyIntegral A.X.hom] [Surjective U.hom]
    (j : U ⟶ A.X) [IsOpenImmersion j.left] : Surjective (TauCeti.GrpObj.difference j).left := by
  constructor
  intro x
  let T := Spec (A.X.left.residueField x)
  let t : T ⟶ S := A.X.left.fromSpecResidueField x ≫ A.X.hom
  let F := Over.pullback t
  let G := (F.mapGrp.obj A).X
  let V := F.obj U
  let j' : V ⟶ G := F.map j
  have hOpen : IsOpenImmersion j'.left := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (Over.isPullback_pullback_map_left t j).flip (inferInstance : IsOpenImmersion j.left)
  have hInt : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton
    (pullback.snd A.X.hom t)
  have hSurj : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom t))
  let a₀ : (Over.map t).obj (𝟙_ (Over T)) ⟶ A.X :=
    Over.homMk (A.X.left.fromSpecResidueField x) (by change t = 𝟙 T ≫ t; simp)
  let E₁ := GroupScheme.baseChangePointMulEquiv t A (𝟙_ (Over T))
  let a : 𝟙_ (Over T) ⟶ G := E₁.symm a₀
  have ha : a.left ≫ pullback.fst A.X.hom t = A.X.left.fromSpecResidueField x := by
    rw [← GroupScheme.baseChangePointMulEquiv_apply_left]
    exact congrArg Over.Hom.left (E₁.apply_symm_apply a₀)
  let L := leftTranslation a
  let D := Set.range j'.left
  obtain ⟨z, _⟩ := V.hom.surjective (IsLocalRing.closedPoint (A.X.left.residueField x))
  have hD : IsOpen D := j'.left.isOpenMap.isOpen_range
  have hDn : D.Nonempty := ⟨j'.left z, Set.mem_range_self z⟩
  have hL : IsIso L.hom.left := (Over.forget T).map_isIso L.hom
  have hDL : (L.hom.left ⁻¹' D).Nonempty := hDn.preimage L.hom.left.surjective
  obtain ⟨y, hy, hLy⟩ := nonempty_preirreducible_inter hD
    (hD.preimage L.hom.left.continuous) hDn hDL
  let W := Over.mk (G.left.fromSpecResidueField y ≫ G.hom)
  let w : W ⟶ G := Over.homMk (G.left.fromSpecResidueField y) rfl
  have h₁ : Set.range w.left ⊆ Set.range j'.left := by
    rintro _ ⟨s, rfl⟩
    exact (G.left.fromSpecResidueField_apply y s).symm ▸ hy
  have h₂ : Set.range (w ≫ L.hom).left ⊆ Set.range j'.left := by
    rintro _ ⟨s, rfl⟩
    change L.hom.left (G.left.fromSpecResidueField y s) ∈ D
    rwa [G.left.fromSpecResidueField_apply]
  let u := liftOverOpenImmersion j' w h₁
  let v := liftOverOpenImmersion j' (w ≫ L.hom) h₂
  have hu : u ≫ j' = w := liftOverOpenImmersion_comp _ _ _
  have hv : v ≫ j' = w ≫ L.hom := liftOverOpenImmersion_comp _ _ _
  let Z := (Over.map t).obj W
  let E := GroupScheme.baseChangePointMulEquiv t A W
  let EU := (Over.mapPullbackAdj t).homEquiv W U
  let u₀ : Z ⟶ U := EU.symm u
  let v₀ : Z ⟶ U := EU.symm v
  have hu₀ : E (u ≫ j') = u₀ ≫ j := by
    rw [GroupScheme.baseChangePointMulEquiv_apply]
    exact (Over.mapPullbackAdj t).homEquiv_naturality_right_symm u j
  have hv₀ : E (v ≫ j') = v₀ ≫ j := by
    rw [GroupScheme.baseChangePointMulEquiv_apply]
    exact (Over.mapPullbackAdj t).homEquiv_naturality_right_symm v j
  have hw : lift u₀ v₀ ≫ TauCeti.GrpObj.difference j = E (toUnit W ≫ a) := by
    rw [TauCeti.GrpObj.lift_comp_difference, ← hu₀, ← hv₀, ← map_div, hu, hv,
      comp_leftTranslation_hom, mul_div_cancel_right]
  have hf : (E (toUnit W ≫ a)).left = W.hom ≫ A.X.left.fromSpecResidueField x := by
    rw [GroupScheme.baseChangePointMulEquiv_apply_left, Over.comp_left, Category.assoc, ha]
    rfl
  let s : W.left := IsLocalRing.closedPoint (G.left.residueField y)
  refine ⟨(lift u₀ v₀).left s, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hw, hf, Scheme.Hom.comp_apply,
    A.X.left.fromSpecResidueField_apply]

#print axioms smooth_difference_of_openImmersion
#print axioms surjective_difference_of_open_meeting_fibres

end
end Lemma42
