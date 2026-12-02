import IgusaFullLevelUniversalNormalizationTransition
import IgusaFullLevelUniversalNormalizationField

/-! # Compatibility of transitions with normalization on the interior -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable {A B S Y : Scheme.{u}} [IsIntegral A] [IsIntegral B] [QuasiSeparatedSpace Y]

abbrev genericInclusion (X : Scheme.{u}) [IsIntegral X] : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

variable (f : A ⟶ S) (g : B ⟶ S) (j : S ⟶ Y)
  (t : A ⟶ B) [IsDominant t] (ht : t ≫ g = f)

include ht in
@[reassoc]
theorem coverNormalizationMapOf_generic :
    (coverGenericMap f j).toNormalization ≫ coverNormalizationMapOf f g j t ht =
      Spec.map t.functionFieldMap ≫ (coverGenericMap g j).toNormalization :=
  (coverGenericMap f j).toNormalization_normalizationMap _ _ _

private theorem specMap_dominant : IsDominant (Spec.map t.functionFieldMap) := by
  have : Surjective (Spec.map t.functionFieldMap) :=
    ⟨fun y ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ y⟩⟩
  infer_instance

include ht in
theorem coverNormalizationMapOf_dominant :
    IsDominant (coverNormalizationMapOf f g j t ht) := by
  have := specMap_dominant t
  have : IsDominant ((coverGenericMap f j).toNormalization ≫ coverNormalizationMapOf f g j t ht) := by
    rw [coverNormalizationMapOf_generic]
    infer_instance
  exact IsDominant.of_comp (coverGenericMap f j).toNormalization _

omit [IsIntegral B] in
@[reassoc]
theorem coverNormalizationInterior_generic [IsFinite f] [IsOpenImmersion j] :
    (genericInclusion A).toNormalization ≫ coverNormalizationInterior f j =
      (coverGenericMap f j).toNormalization := by
  let a := genericInclusion A
  let q := a ≫ f
  let H : IsPullback (𝟙 (Spec A.functionField)) q (q ≫ j) j :=
    .of_horiz_isIso_mono ⟨by simp⟩
  let e := H.isoPullback
  simp [coverNormalizationInterior, coverNormalizationInteriorIso, normalizationCompIso,
    normalizationOpenIso]
  change q.toNormalization ≫ q.normalizationMap (pullback.snd (q ≫ j) j) e.hom
    (IsPullback.isoPullback_hom_snd H) ≫ (q ≫ j).normalizationPullback j ≫ pullback.fst _ _ = _
  rw [Scheme.Hom.toNormalization_normalizationMap_assoc]
  calc
    _ = e.hom ≫ pullback.fst (q ≫ j) j ≫ (q ≫ j).toNormalization :=
      congrArg (e.hom ≫ ·) ((q ≫ j).toNormalization_normalizationPullback_fst j)
    _ = _ := by
      rw [← Category.assoc, IsPullback.isoPullback_hom_fst, Category.id_comp]

variable [IsFinite t]

/-- The extension of a finite dominant map to the normalizations of its source and target. -/
def affineNormalizationStep :
    (genericInclusion A).normalization ⟶ (genericInclusion B).normalization :=
  (normalizationCompIso (genericInclusion A) t).hom ≫
    (genericInclusion A ≫ t).normalizationDesc
      (Spec.map t.functionFieldMap ≫ (genericInclusion B).toNormalization)
      (genericInclusion B).fromNormalization
      (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization,
        Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk])

@[reassoc]
theorem affineNormalizationStep_comp :
    affineNormalizationStep t ≫ (genericInclusion B).fromNormalization =
      (genericInclusion A).fromNormalization ≫ t := by
  rw [affineNormalizationStep, Category.assoc, Scheme.Hom.normalizationDesc_comp,
    normalizationCompIso_hom_comp]

@[reassoc]
theorem affineNormalizationStep_generic :
    (genericInclusion A).toNormalization ≫ affineNormalizationStep t =
      Spec.map t.functionFieldMap ≫ (genericInclusion B).toNormalization := by
  simp [affineNormalizationStep, normalizationCompIso]

theorem affineNormalizationStep_dominant : IsDominant (affineNormalizationStep t) := by
  have := specMap_dominant t
  have : IsDominant ((genericInclusion A).toNormalization ≫ affineNormalizationStep t) := by
    rw [affineNormalizationStep_generic]
    infer_instance
  exact IsDominant.of_comp (genericInclusion A).toNormalization _

variable [IsFinite f] [IsFinite g] [IsOpenImmersion j]

include ht in
/-- The transition of proper normalizations restricts on the interior to the normalization
of the transition of affine covers. -/
@[reassoc]
theorem coverNormalizationInterior_natural :
    coverNormalizationInterior f j ≫ coverNormalizationMapOf f g j t ht =
      affineNormalizationStep t ≫ coverNormalizationInterior g j := by
  have : IsDominant (genericInclusion A).toNormalization := inferInstance
  refine ext_of_isDominant_of_isSeparated (coverNormalizationMap g j) ?_
    (genericInclusion A).toNormalization ?_
  · calc
      _ = ((genericInclusion A).fromNormalization ≫ f) ≫ j := by
        rw [Category.assoc, coverNormalizationMapOf_comp, (coverNormalizationInterior_isPullback f j).w]
      _ = (affineNormalizationStep t ≫ (genericInclusion B).fromNormalization) ≫ g ≫ j := by
        rw [affineNormalizationStep_comp]
        exact congrArg ((genericInclusion A).fromNormalization ≫ ·)
          (congrArg (· ≫ j) ht.symm |>.trans (Category.assoc t g j))
      _ = _ := by
        rw [Category.assoc, ← Category.assoc ((genericInclusion B).fromNormalization) g j,
          ← (coverNormalizationInterior_isPullback g j).w, ← Category.assoc]
  · calc
      _ = (coverGenericMap f j).toNormalization ≫ coverNormalizationMapOf f g j t ht := by
        rw [← Category.assoc, coverNormalizationInterior_generic]
      _ = Spec.map t.functionFieldMap ≫ (coverGenericMap g j).toNormalization :=
        coverNormalizationMapOf_generic f g j t ht
      _ = _ := by
        rw [← coverNormalizationInterior_generic g j, ← Category.assoc,
          ← affineNormalizationStep_generic t, Category.assoc]

private theorem functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {a b : X ⟶ Y} [IsDominant a] [IsDominant b] (h : a = b) :
    a.functionFieldMap = b.functionFieldMap := by
  subst b
  rfl

variable {K : Type u} [Field K]
  (mA : A ⟶ Spec (.of K)) [LocallyOfFiniteType mA]
  (mB : B ⟶ Spec (.of K)) [LocallyOfFiniteType mB]

include mA mB ht in
/-- The extension of rational functions along the proper step agrees with the extension
along the affine step under fraction-field isomorphisms. -/
theorem coverNormalizationMapOf_functionField :
    let _ := coverNormalizationMapOf_dominant f g j t ht
    ∃ (eA : A.functionField ≅ (coverNormalization f j).functionField)
      (eB : B.functionField ≅ (coverNormalization g j).functionField),
      t.functionFieldMap ≫ eA.hom = eB.hom ≫ (coverNormalizationMapOf f g j t ht).functionFieldMap := by
  let nA := (genericInclusion A).fromNormalization
  let nB := (genericInclusion B).fromNormalization
  let iA := coverNormalizationInterior f j
  let iB := coverNormalizationInterior g j
  let a := affineNormalizationStep t
  let T := coverNormalizationMapOf f g j t ht
  have : IsFinite nA := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType mA
  have : IsFinite nB := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType mB
  have : IsModification nA := inferInstanceAs (IsModification (genericInclusion A).fromNormalization)
  have : IsModification nB := inferInstanceAs (IsModification (genericInclusion B).fromNormalization)
  have : IsDominant nA := inferInstance
  have : IsDominant nB := inferInstance
  have : IsDominant iA := isDominant_of_isOpenImmersion iA
  have : IsDominant iB := isDominant_of_isOpenImmersion iB
  have : IsDominant a := affineNormalizationStep_dominant t
  have : IsDominant T := coverNormalizationMapOf_dominant f g j t ht
  have : IsIso nA.functionFieldMap := IsModification.isIso_functionFieldMap nA
  have : IsIso nB.functionFieldMap := IsModification.isIso_functionFieldMap nB
  let iAF := asIso iA.functionFieldMap
  let iBF := asIso iB.functionFieldMap
  have hAff : nB.functionFieldMap ≫ a.functionFieldMap =
      t.functionFieldMap ≫ nA.functionFieldMap :=
    (Scheme.Hom.functionFieldMap_comp a nB).symm.trans
      ((functionFieldMap_congr (affineNormalizationStep_comp t)).trans
        (Scheme.Hom.functionFieldMap_comp nA t))
  have hPr : T.functionFieldMap ≫ iA.functionFieldMap =
      iB.functionFieldMap ≫ a.functionFieldMap :=
    (Scheme.Hom.functionFieldMap_comp iA T).symm.trans
      ((functionFieldMap_congr (coverNormalizationInterior_natural f g j t ht)).trans
        (Scheme.Hom.functionFieldMap_comp a iB))
  refine ⟨asIso nA.functionFieldMap ≪≫ iAF.symm, asIso nB.functionFieldMap ≪≫ iBF.symm, ?_⟩
  apply (cancel_mono iAF.hom).mp
  change (t.functionFieldMap ≫ nA.functionFieldMap ≫ iAF.inv) ≫ iAF.hom =
    ((nB.functionFieldMap ≫ iBF.inv) ≫ T.functionFieldMap) ≫ iAF.hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc]
  change t.functionFieldMap ≫ nA.functionFieldMap =
    nB.functionFieldMap ≫ iBF.inv ≫ T.functionFieldMap ≫ iA.functionFieldMap
  rw [hPr, ← Category.assoc iBF.inv, ← show iBF.hom = iB.functionFieldMap from rfl,
    Iso.inv_hom_id, Category.id_comp, hAff]


#print axioms coverNormalizationInterior_natural
#print axioms coverNormalizationMapOf_functionField

end

end IgusaFullLevelUniversal
