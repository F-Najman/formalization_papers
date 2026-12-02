import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Translation on the vertical local ring of an elliptic Weierstrass model -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u

section Projective

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- Translation of the projective Weierstrass model by an integral section. -/
def projModelTranslation (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) :
    W.projModel ≅ W.projModel := (Over.forget _).mapIso (leftTranslation P)

@[simp, reassoc]
theorem projModelTranslation_over (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) :
    (projModelTranslation W P).hom ≫ W.projModelOver = W.projModelOver :=
  Over.w (leftTranslation P).hom

@[simp, reassoc]
theorem comp_projModelTranslation {Z : Over (Spec (.of R))} (x : Z ⟶ Over.mk W.projModelOver)
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) :
    x.left ≫ (projModelTranslation W P).hom = ((toUnit Z ≫ P) * x).left :=
  congrArg Over.Hom.left (comp_leftTranslation_hom x P)

variable {L : Type u} [CommRing L] (f : R →+* L)

/-- The pullback of a section of the projective Weierstrass model. -/
def projModelSectionBaseChange
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) :
    𝟙_ (Over (Spec (.of L))) ⟶ Over.mk (W.map f).projModelOver :=
  Over.homMk ((W.isPullback_projModelBaseChange f).lift
    (Spec.map (CommRingCat.ofHom f) ≫ P.left) (𝟙 _) (by
      simp [Category.assoc, show P.left ≫ W.projModelOver = 𝟙 _ from Over.w P])) (by simp)

omit [W.IsElliptic] in
@[simp, reassoc]
theorem projModelSectionBaseChange_comp
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) :
    (projModelSectionBaseChange W f P).left ≫ W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ P.left := by
  simp [projModelSectionBaseChange]

/-- Base change of projective Weierstrass models intertwines their translations. -/
@[reassoc]
theorem projModelTranslation_baseChange
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) :
    (projModelTranslation (W.map f) (projModelSectionBaseChange W f P)).hom ≫
        W.projModelBaseChange f = W.projModelBaseChange f ≫ (projModelTranslation W P).hom := by
  change (leftTranslation (projModelSectionBaseChange W f P)).hom.left ≫ _ = _ ≫
    (leftTranslation P).hom.left
  simp only [leftTranslation_hom, Hom.mul_def, Over.comp_left, Over.lift_left,
    mul_projModelOver_left, Category.assoc, additionMorphism_projModelBaseChange]
  simp only [← Category.assoc]
  apply congrArg (· ≫ W.additionMorphism)
  apply pullback.hom_ext <;> simp

end Projective

section LocalAction

private def pointedStalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    Y.presheaf.stalk y ⟶ X.presheaf.stalk x :=
  (Y.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ f.stalkMap x

private theorem pointedStalkMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z) :
    pointedStalkMap (f ≫ g) (show (f ≫ g) x = z from (congrArg g hf).trans hg) =
      pointedStalkMap g hg ≫ pointedStalkMap f hf := by
  subst y z
  simp [pointedStalkMap, Scheme.Hom.stalkMap_comp, TopCat.Presheaf.stalkCongr_hom]

private theorem pointedStalkMap_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} {x : X} {y : Y}
    (h : f = g) (hf : f x = y) (hg : g x = y) : pointedStalkMap f hf = pointedStalkMap g hg := by
  subst g; rfl

/-- An automorphism fixing a point acts by a ring automorphism of its stalk. -/
def fixedPointStalkEquiv {X : Scheme.{u}} (t : X ≅ X) {x : X} (h : t.hom x = x) :
    X.presheaf.stalk x ≃+* X.presheaf.stalk x :=
  ((X.presheaf.stalkCongr (.of_eq h.symm)) ≪≫ asIso (t.hom.stalkMap x)).commRingCatIsoToRingEquiv

/-- At the generic point of a fibre, reduction intertwines an automorphism of the total space
with the pullback on the function field of the fibre. -/
theorem fixedPointStalkEquiv_stalkMap {X Y : Scheme.{u}} [IrreducibleSpace Y]
    (i : Y ⟶ X) (t : X ≅ X) (tY : Y ≅ Y) (hc : i ≫ t.hom = tY.hom ≫ i)
    (h : t.hom (i (genericPoint Y)) = i (genericPoint Y))
    (g : X.presheaf.stalk (i (genericPoint Y))) :
    (i.stalkMap (genericPoint Y)).hom (fixedPointStalkEquiv t h g) =
      tY.hom.functionFieldMap.hom ((i.stalkMap (genericPoint Y)).hom g) := by
  let x₀ := genericPoint Y
  have hy : tY.hom x₀ = x₀ := tY.hom.genericPoint_eq_of_isDominant
  have hi : pointedStalkMap i (rfl : i x₀ = i x₀) = i.stalkMap x₀ := by
    simp [pointedStalkMap, TopCat.Presheaf.stalkCongr_hom]
  have he : pointedStalkMap tY.hom hy = tY.hom.functionFieldMap := by
    rfl
  have H := pointedStalkMap_congr hc
    (show (i ≫ t.hom) x₀ = i x₀ from h)
    (show (tY.hom ≫ i) x₀ = i x₀ from congrArg i hy)
  rw [pointedStalkMap_comp i t.hom rfl h,
    pointedStalkMap_comp tY.hom i hy rfl, he, hi] at H
  exact congrArg (fun m ↦ m.hom g) H

/-- The same stalk automorphism intertwines the inclusion into the function field of the total
space with its pullback by the original automorphism. -/
theorem fixedPointStalkEquiv_algebraMap {X : Scheme.{u}} [IrreducibleSpace X]
    (t : X ≅ X) {x : X} (h : t.hom x = x) (g : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk x) X.functionField (fixedPointStalkEquiv t h g) =
      t.hom.functionFieldMap.hom (algebraMap (X.presheaf.stalk x) X.functionField g) := by
  let g' := (X.presheaf.stalkCongr (.of_eq h.symm)).hom g
  have hff := (t.hom.functionFieldMap_algebraMap_stalk x g').symm
  rw [show algebraMap (X.presheaf.stalk (t.hom x)) X.functionField g' =
      algebraMap (X.presheaf.stalk x) X.functionField g by
    simpa only [g', TopCat.Presheaf.stalkCongr_hom] using
      Scheme.algebraMap_stalkSpecializes (.of_eq h) g] at hff
  exact hff

end LocalAction

section ClosedFibre

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  (W : WeierstrassCurve R) [W.IsElliptic]
variable (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver)

private abbrev res := IsLocalRing.residue R
private abbrev V := W.map (res (R := R))
private abbrev closedIncl := W.projModelBaseChange (res (R := R))

omit [IsDomain R] in
/-- Integral translation fixes the generic image of the special fibre. -/
theorem projModelTranslation_fixes_closedGeneric :
    (projModelTranslation W P).hom ((closedIncl W) (genericPoint (V W).projModel)) =
      (closedIncl W) (genericPoint (V W).projModel) := by
  let f := res (R := R)
  let tV := projModelTranslation (W.map f) (projModelSectionBaseChange W f P)
  have hg := tV.hom.genericPoint_eq_of_isDominant
  have h := projModelTranslation_baseChange W f P
  change ((W.projModelBaseChange f) ≫ (projModelTranslation W P).hom)
    (genericPoint (W.map f).projModel) = _
  rw [← h, Scheme.Hom.comp_apply, hg]

/-- Translation by a section on the local ring at the generic point of the special fibre. -/
def projModelTranslation_verticalStalk :
    W.projModel.presheaf.stalk ((closedIncl W) (genericPoint (V W).projModel)) ≃+*
      W.projModel.presheaf.stalk ((closedIncl W) (genericPoint (V W).projModel)) :=
  fixedPointStalkEquiv (projModelTranslation W P) (projModelTranslation_fixes_closedGeneric W P)

omit [IsDomain R] in
/-- The vertical translation agrees under specialization with pullback by translation of the
specialized section. The reduction homomorphism is the actual closed-fibre stalk map. -/
theorem projModelTranslation_verticalStalk_specializes
    (g : W.projModel.presheaf.stalk ((closedIncl W) (genericPoint (V W).projModel))) :
    ((closedIncl W).stalkMap _).hom (projModelTranslation_verticalStalk W P g) =
      (projModelTranslation (V W) (projModelSectionBaseChange W (res (R := R)) P)).hom.functionFieldMap.hom
        (((closedIncl W).stalkMap _).hom g) :=
  fixedPointStalkEquiv_stalkMap _ _ _
    (projModelTranslation_baseChange W (res (R := R)) P).symm
    (projModelTranslation_fixes_closedGeneric W P) g

/-- The vertical translation agrees with pullback by the integral translation on the function
field of the total space. -/
theorem projModelTranslation_verticalStalk_generic
    (g : W.projModel.presheaf.stalk ((closedIncl W) (genericPoint (V W).projModel))) :
    algebraMap _ W.projModel.functionField (projModelTranslation_verticalStalk W P g) =
      (projModelTranslation W P).hom.functionFieldMap.hom
        (algebraMap _ W.projModel.functionField g) :=
  fixedPointStalkEquiv_algebraMap _ (projModelTranslation_fixes_closedGeneric W P) g

end ClosedFibre

section AffineTranslation

variable {K : Type u} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The projective section associated to an equation-level point. -/
def projModelSectionOfPoint (P : W.toAffine.Point) :
    𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.projModelOver :=
  W.projModelPointsMulEquiv.symm (Multiplicative.ofAdd P)

private theorem projModelSectionOfPoint_zero : (projModelSectionOfPoint W 0).left = W.projModelZero := by
  change (W.projModelPointsMulEquiv.symm 1).left = _
  rw [map_one]
  exact one_projModelOver_left W

private theorem projModelSectionOfPoint_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    (projModelSectionOfPoint W (.some x y h)).left = W.projModelAffinePoint h.1 := by
  have hP : W.toProjective.Nonsingular ![x, y, 1] := (Projective.nonsingular_some _ _).mpr h
  have hE : (W.toProjective.map (RingHom.id K)).Equation ![x, y, 1] := hP.1
  have hi : IsUnit (![x, y, 1] 2) := by simp
  rw [projModelSectionOfPoint, projModelPointsMulEquiv_symm_apply_left, toAdd_ofAdd,
    projModelAffinePoint_def]
  exact congrArg Subtype.val <| (Equiv.symm_apply_eq _).mpr <|
    ((projModelPointsEquiv_projModelPoint _ hE hi).trans
      (Projective.Point.toAffine_some hP)).symm

private def projModelPointOver {L : Type u} [Field L] [DecidableEq L] (f : K →+* L)
    (P : (W.map f).toAffine.Point) : Spec (.of L) ⟶ W.projModel :=
  (projModelSectionOfPoint (W.map f) P).left ≫ W.projModelBaseChange f

omit [DecidableEq K] in
private theorem projModelPointOver_some {L : Type u} [Field L] [DecidableEq L] (f : K →+* L)
    {x y : L} (h : (W.map f).toAffine.Nonsingular x y) :
    projModelPointOver W f (.some x y h) =
      W.projModelPoint f (P := ![x, y, 1]) ((Projective.equation_some _ _).mpr h.1) (i := 2)
        (by simp) := by
  rw [projModelPointOver, projModelSectionOfPoint, projModelPointsMulEquiv_symm_apply_left, toAdd_ofAdd]
  exact projModelPointsEquiv_symm_some_projModelBaseChange W f h

omit [DecidableEq K] in
private theorem projModelPointOver_zero {L : Type u} [Field L] [DecidableEq L] (f : K →+* L) :
    projModelPointOver W f 0 = Spec.map (CommRingCat.ofHom f) ≫ W.projModelZero := by
  simp [projModelPointOver, projModelSectionOfPoint_zero]

private theorem sectionBaseChange_point {L : Type u} [Field L] [DecidableEq L] [Algebra K L]
    (P : W.toAffine.Point) :
    projModelSectionBaseChange W (algebraMap K L) (projModelSectionOfPoint W P) =
      projModelSectionOfPoint (W.map (algebraMap K L))
        (Point.baseChange (W' := W.toAffine) K L (Point.equivBaseChangeSelf W.toAffine P)) := by
  apply Over.OverMorphism.ext
  apply (W.isPullback_projModelBaseChange (algebraMap K L)).hom_ext
  · rw [projModelSectionBaseChange_comp]
    cases P with
    | zero =>
      rw [← Point.zero_def, map_zero, map_zero]
      simp [projModelSectionOfPoint_zero]
    | some x y h =>
      rw [Point.equivBaseChangeSelf_some, Point.map_some, projModelSectionOfPoint_some,
        projModelSectionOfPoint_some]
      exact (projModelAffinePoint_projModelBaseChange W (algebraMap K L) h.1).symm
  · have h₁ := Over.w (projModelSectionBaseChange W (algebraMap K L) (projModelSectionOfPoint W P))
    have h₂ := Over.w (projModelSectionOfPoint (W.map (algebraMap K L))
      (Point.baseChange (W' := W.toAffine) K L (Point.equivBaseChangeSelf W.toAffine P)))
    exact h₁.trans h₂.symm

omit [DecidableEq K] in
private theorem SpecMap_projModelPointOver {L : Type u} [Field L] [DecidableEq L] [Algebra K L]
    (σ : L →ₐ[K] L) (P : (W⁄L).toAffine.Point) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ projModelPointOver W (algebraMap K L) P =
      projModelPointOver W (algebraMap K L) (Point.map σ P) := by
  cases P with
  | zero =>
    rw [← Point.zero_def, Point.map_zero, projModelPointOver_zero, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rw [show σ.toRingHom.comp (algebraMap K L) = algebraMap K L from
      AlgHom.comp_algebraMap σ]
  | some x y h =>
    rw [Point.map_some, projModelPointOver_some, projModelPointOver_some, SpecMap_projModelPoint]
    apply projModelPoint_eq_projModelPoint_iff.mpr
    refine ⟨AlgHom.comp_algebraMap σ, 1, funext fun i ↦ ?_⟩
    fin_cases i <;> simp

omit [DecidableEq K] in
private theorem projModelPointOver_generic :
    projModelPointOver W (algebraMap K W.toAffine.FunctionField) (Affine.genericPoint W.toAffine) =
      Spec.map (CommRingCat.ofHom (W.projModelFunctionFieldEquiv : W.projModel.functionField →+*
        W.toAffine.FunctionField)) ≫ W.projModel.fromSpecStalk (genericPoint W.projModel) := by
  rw [Affine.genericPoint_eq_some, projModelPointOver_some]
  exact W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk.symm

private theorem translationPointOver_generic
    (P : W.toAffine.Point) :
    projModelPointOver W (algebraMap K W.toAffine.FunctionField) (Affine.genericPoint W.toAffine) ≫
        (projModelTranslation W (projModelSectionOfPoint W P)).hom =
      Spec.map (CommRingCat.ofHom (translation W.toAffine
        (Point.equivBaseChangeSelf W.toAffine P)).toRingHom) ≫
        projModelPointOver W (algebraMap K W.toAffine.FunctionField) (Affine.genericPoint W.toAffine) := by
  let f := algebraMap K W.toAffine.FunctionField
  let P' := projModelSectionOfPoint W P
  let Q := projModelSectionOfPoint (W.map f) (Affine.genericPoint W.toAffine)
  let σ := translation W.toAffine (Point.equivBaseChangeSelf W.toAffine P)
  have hσ := SpecMap_projModelPointOver W σ.toAlgHom (Affine.genericPoint W.toAffine)
  have hgen : Point.map σ.toAlgHom (Affine.genericPoint W.toAffine) =
      Affine.translatedGenericPoint W.toAffine (Point.equivBaseChangeSelf W.toAffine P) :=
    Affine.map_translation_genericPoint W.toAffine _
  rw [hgen, Affine.translatedGenericPoint_def] at hσ
  change (Q.left ≫ W.projModelBaseChange f) ≫ (projModelTranslation W P').hom =
    Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫
      projModelPointOver W f (Affine.genericPoint W.toAffine)
  rw [Category.assoc, ← projModelTranslation_baseChange W f P', ← Category.assoc,
    comp_projModelTranslation, sectionBaseChange_point, hσ]
  have h : (toUnit (𝟙_ (Over (Spec (.of W.toAffine.FunctionField)))) ≫
        projModelSectionOfPoint (W.map f) (Point.baseChange (W' := W.toAffine) K
          W.toAffine.FunctionField (Point.equivBaseChangeSelf W.toAffine P))) * Q =
      projModelSectionOfPoint (W.map f) (Affine.genericPoint W.toAffine +
        Point.baseChange (W' := W.toAffine) K W.toAffine.FunctionField
          (Point.equivBaseChangeSelf W.toAffine P)) := by
    rw [show toUnit (𝟙_ (Over (Spec (.of W.toAffine.FunctionField)))) = 𝟙 _ from
      isTerminalTensorUnit.hom_ext _ _, Category.id_comp]
    simp only [Q, projModelSectionOfPoint, ofAdd_add, map_mul]
    exact mul_comm _ _
  rw [h, projModelPointOver]

/-- The actual scheme translation pulls back functions by the equation-level `translation`
used to define the Weil pairing. -/
theorem projModelTranslation_functionFieldEquiv (P : W.toAffine.Point)
    (z : W.projModel.functionField) :
    W.projModelFunctionFieldEquiv
      ((projModelTranslation W (projModelSectionOfPoint W P)).hom.functionFieldMap.hom z) =
      translation W.toAffine (Point.equivBaseChangeSelf W.toAffine P) (W.projModelFunctionFieldEquiv z) := by
  classical
  let e := W.projModelFunctionFieldEquiv
  let σ := translation W.toAffine (Point.equivBaseChangeSelf W.toAffine P)
  let t := (projModelTranslation W (projModelSectionOfPoint W P)).hom
  let φ : W.projModel.functionField ⟶ W.projModel.functionField :=
    CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom
  have hg := translationPointOver_generic W P
  rw [projModelPointOver_generic] at hg
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ W.projModel.fromSpecStalk (genericPoint W.projModel)) ≫
      t = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      W.projModel.fromSpecStalk (genericPoint W.projModel) at hg
  have he : φ = t.functionFieldMap := by
    apply (t.eq_functionFieldMap_iff _).mpr
    dsimp only [φ]
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ← hg, Category.assoc]
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    simp [e]
    exact Category.id_comp _
  change e (t.functionFieldMap.hom z) = σ (e z)
  rw [← he]
  exact e.apply_symm_apply _

end AffineTranslation

section GoodReduction

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  (E : WeierstrassCurve R) [E.IsElliptic]
  (S : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk E.projModelOver)

private abbrev Eκ := E.map (IsLocalRing.residue R)
private abbrev iκ := E.projModelBaseChange (IsLocalRing.residue R)
private abbrev ξ := iκ E (genericPoint (Eκ E).projModel)

/-- The reduction from the vertical local ring to the affine function field of the good special
fibre. -/
def projModelVerticalReduction : E.projModel.presheaf.stalk (ξ E) →+* (Eκ E).toAffine.FunctionField :=
  (Eκ E).projModelFunctionFieldEquiv.toRingHom.comp ((iκ E).stalkMap _).hom

omit [IsDomain R] [E.IsElliptic] in
theorem projModelVerticalReduction_surjective : Function.Surjective (projModelVerticalReduction E) := by
  let : IsClosedImmersion (iκ E) := MorphismProperty.of_isPullback
    (E.isPullback_projModelBaseChange (IsLocalRing.residue R)).flip
    (isClosedImmersion_Spec_map_residue R)
  exact (Eκ E).projModelFunctionFieldEquiv.surjective.comp
    ((iκ E).stalkMap_surjective (genericPoint (Eκ E).projModel))

omit [IsDomain R] [E.IsElliptic] in
/-- The actual special-fibre function field is the residue field of the vertical local ring. -/
theorem projModelVerticalReduction_ker :
    RingHom.ker (projModelVerticalReduction E) =
      IsLocalRing.maximalIdeal (E.projModel.presheaf.stalk (ξ E)) :=
  IsLocalRing.ker_eq_maximalIdeal _ (projModelVerticalReduction_surjective E)

omit [IsDomain R] in
/-- Reduction intertwines translation of the actual vertical local ring and equation-level
translation by the special fibre point. -/
theorem projModelVerticalReduction_translate [DecidableEq (IsLocalRing.ResidueField R)]
    (P : (Eκ E).toAffine.Point)
    (hP : projModelSectionBaseChange E (IsLocalRing.residue R) S = projModelSectionOfPoint (Eκ E) P)
    (z : E.projModel.presheaf.stalk (ξ E)) :
    projModelVerticalReduction E (projModelTranslation_verticalStalk E S z) =
      translation (Eκ E).toAffine (Point.equivBaseChangeSelf (Eκ E).toAffine P)
        (projModelVerticalReduction E z) := by
  change (Eκ E).projModelFunctionFieldEquiv (((iκ E).stalkMap _).hom
    (projModelTranslation_verticalStalk E S z)) = _
  rw [projModelTranslation_verticalStalk_specializes E S z, hP]
  exact projModelTranslation_functionFieldEquiv (Eκ E) P _

end GoodReduction

section GenericFibre

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (E : WeierstrassCurve R) [E.IsElliptic]
  (S : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk E.projModelOver)
variable (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

private abbrev iF := E.projModelBaseChange (algebraMap R F)
private abbrev EF := E.map (algebraMap R F)

private instance : IsOpenImmersion (iF E F) := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R F))) :=
    isOpenImmersion_Spec_map_fractionRing R F
  exact MorphismProperty.of_isPullback (E.isPullback_projModelBaseChange (algebraMap R F)).flip
    (show IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R F))) from inferInstance)

/-- The generic embedding from the vertical local ring into the affine function field of the good
reduction model's generic fibre. -/
def projModelVerticalGenericEmbedding : E.projModel.presheaf.stalk (ξ E) →+* (EF E F).toAffine.FunctionField :=
  (EF E F).projModelFunctionFieldEquiv.toRingHom.comp ((iF E F).functionFieldMap.hom.comp (algebraMap _ _))

omit [E.IsElliptic] in
theorem projModelVerticalGenericEmbedding_injective :
    Function.Injective (projModelVerticalGenericEmbedding E F) :=
  (EF E F).projModelFunctionFieldEquiv.injective.comp <|
    (iF E F).functionFieldMap.hom.injective.comp (IsFractionRing.injective _ _)

private theorem functionFieldMap_congr {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) : f.functionFieldMap = g.functionFieldMap := by
  subst g; rfl

/-- The generic embedding intertwines translation of the vertical local ring and equation-level
translation by the generic fibre point. -/
theorem projModelVerticalGenericEmbedding_translate [DecidableEq F]
    (P : (EF E F).toAffine.Point)
    (hP : projModelSectionBaseChange E (algebraMap R F) S = projModelSectionOfPoint (EF E F) P)
    (z : E.projModel.presheaf.stalk (ξ E)) :
    projModelVerticalGenericEmbedding E F (projModelTranslation_verticalStalk E S z) =
      translation (EF E F).toAffine (Point.equivBaseChangeSelf (EF E F).toAffine P)
        (projModelVerticalGenericEmbedding E F z) := by
  let f := algebraMap R F
  let i := iF E F
  let t := (projModelTranslation E S).hom
  let tF := (projModelTranslation (EF E F) (projModelSectionOfPoint (EF E F) P)).hom
  have h : tF ≫ i = i ≫ t := by
    simpa only [tF, i, t, f, hP] using projModelTranslation_baseChange E f S
  have hm := functionFieldMap_congr h
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hm
  change (EF E F).projModelFunctionFieldEquiv (i.functionFieldMap.hom
    (algebraMap _ _ (projModelTranslation_verticalStalk E S z))) = _
  rw [projModelTranslation_verticalStalk_generic E S z]
  rw [show i.functionFieldMap.hom (t.functionFieldMap.hom (algebraMap _ _ z)) =
      tF.functionFieldMap.hom (i.functionFieldMap.hom (algebraMap _ _ z)) from
    (congrArg (fun m ↦ m.hom (algebraMap _ _ z)) hm).symm]
  exact projModelTranslation_functionFieldEquiv (EF E F) P _

end GenericFibre

#print axioms projModelTranslation_baseChange
#print axioms projModelTranslation_verticalStalk_specializes
#print axioms projModelTranslation_verticalStalk_generic
#print axioms projModelTranslation_functionFieldEquiv
#print axioms projModelVerticalReduction_translate
#print axioms projModelVerticalGenericEmbedding_translate

end
end IgusaPrescribedPairing
