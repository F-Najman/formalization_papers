import IgusaFullLevelUniversalNormalization

/-!
# Restricting the proper normalization to the primitive affine cover
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section Comparison

variable {A X S : Scheme.{u}} (h : A ⟶ X) [QuasiCompact h] [QuasiSeparated h]
  (f : X ⟶ S) [IsIntegralHom f]

private abbrev descComp : (h ≫ f).normalization ⟶ X :=
  (h ≫ f).normalizationDesc h f rfl

private abbrev toCompNormalization : h.normalization ⟶ (h ≫ f).normalization :=
  h.normalizationDesc (h ≫ f).toNormalization (descComp h f) (by simp [descComp])

private abbrev fromCompNormalization : (h ≫ f).normalization ⟶ h.normalization :=
  (h ≫ f).normalizationDesc h.toNormalization (h.fromNormalization ≫ f) (by simp)

private theorem fromCompNormalization_comp :
    fromCompNormalization h f ≫ h.fromNormalization = descComp h f := by
  refine Scheme.Hom.normalization.hom_ext (h ≫ f) _ _ f ?_ ?_ ?_
  · simp [fromCompNormalization, descComp]
  · rw [Category.assoc]
    exact (h ≫ f).normalizationDesc_comp _ _ _
  · exact (h ≫ f).normalizationDesc_comp _ _ _

private theorem toCompNormalization_comp :
    toCompNormalization h f ≫ descComp h f = h.fromNormalization :=
  h.normalizationDesc_comp _ _ _

/-- Composing with an integral morphism does not change the normalized scheme. -/
def normalizationCompIso : h.normalization ≅ (h ≫ f).normalization where
  hom := toCompNormalization h f
  inv := fromCompNormalization h f
  hom_inv_id := by
    refine Scheme.Hom.normalization.hom_ext h _ _ h.fromNormalization ?_ ?_ (Category.id_comp _)
    · simp [toCompNormalization, fromCompNormalization]
    · rw [Category.assoc, fromCompNormalization_comp, toCompNormalization_comp]
  inv_hom_id := by
    refine Scheme.Hom.normalization.hom_ext (h ≫ f) _ _ (h ≫ f).fromNormalization ?_ ?_
      (Category.id_comp _)
    · simp [toCompNormalization, fromCompNormalization]
    · calc
        _ = fromCompNormalization h f ≫
            (toCompNormalization h f ≫ descComp h f) ≫ f := by
          rw [← Scheme.Hom.normalizationDesc_comp (h ≫ f) h f rfl]
          simp only [Category.assoc]
        _ = _ := by
          rw [toCompNormalization_comp, ← Category.assoc, fromCompNormalization_comp]
          exact (h ≫ f).normalizationDesc_comp _ _ _

@[reassoc]
theorem normalizationCompIso_hom_comp :
    (normalizationCompIso h f).hom ≫ (h ≫ f).fromNormalization = h.fromNormalization ≫ f := by
  change toCompNormalization h f ≫ (h ≫ f).fromNormalization = _
  rw [← Scheme.Hom.normalizationDesc_comp (h ≫ f) h f rfl, ← Category.assoc,
    toCompNormalization_comp]

end Comparison

section Restriction

private def normalizationIsoOfIso {A A' S : Scheme.{u}} (g : A ⟶ S) (g' : A' ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    (e : A ≅ A') (h : e.hom ≫ g' = g) : g.normalization ≅ g'.normalization where
  hom := g.normalizationMap g' e.hom h
  inv := g'.normalizationMap g e.inv (by rw [← h, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization ?_ ?_ (Category.id_comp _)
    · simp
    · simp
  inv_hom_id := by
    refine Scheme.Hom.normalization.hom_ext g' _ _ g'.fromNormalization ?_ ?_ (Category.id_comp _)
    · simp
    · simp

variable {A S Y : Scheme.{u}} (g : A ⟶ S) (j : S ⟶ Y)
  [QuasiCompact g] [QuasiSeparated g] [QuasiCompact (g ≫ j)] [QuasiSeparated (g ≫ j)]
  [IsOpenImmersion j]

private def pullbackOpenSource : A ≅ pullback (g ≫ j) j :=
  (show IsPullback (𝟙 A) g (g ≫ j) j from .of_horiz_isIso_mono ⟨by simp⟩).isoPullback

omit [QuasiCompact g] [QuasiSeparated g] [QuasiCompact (g ≫ j)] [QuasiSeparated (g ≫ j)] in
private theorem pullbackOpenSource_comp :
    (pullbackOpenSource g j).hom ≫ pullback.snd (g ≫ j) j = g := by
  unfold pullbackOpenSource
  exact IsPullback.isoPullback_hom_snd _

/-- Normalization commutes with restriction to an open through which the generic
morphism factors. -/
def normalizationOpenIso :
    g.normalization ≅ pullback (g ≫ j).fromNormalization j :=
  normalizationIsoOfIso g (pullback.snd (g ≫ j) j) (pullbackOpenSource g j)
      (pullbackOpenSource_comp g j) ≪≫
    asIso ((g ≫ j).normalizationPullback j)

@[reassoc]
theorem normalizationOpenIso_hom_comp :
    (normalizationOpenIso g j).hom ≫ pullback.snd (g ≫ j).fromNormalization j =
      g.fromNormalization := by
  simp [normalizationOpenIso, normalizationIsoOfIso]

end Restriction

section Cover

variable {X S Y : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace Y]
  (f : X ⟶ S) [IsFinite f] (j : S ⟶ Y) [IsOpenImmersion j]

private abbrev h : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)

/-- The proper normalization restricts over the affine full-level curve to the
normalization of the primitive cover itself. -/
def coverNormalizationInteriorIso :
    (h (X := X)).normalization ≅ pullback (coverNormalizationMap f j) j :=
  normalizationCompIso (h (X := X)) f ≪≫ normalizationOpenIso (h (X := X) ≫ f) j

/-- Open comparison of the normalized affine cover with the proper normalization. -/
abbrev coverNormalizationInterior :
    (h (X := X)).normalization ⟶ coverNormalization f j :=
  (coverNormalizationInteriorIso f j).hom ≫ pullback.fst (coverNormalizationMap f j) j

instance coverNormalizationInterior_open :
    IsOpenImmersion (coverNormalizationInterior f j) := by
  have : IsOpenImmersion (pullback.fst (coverNormalizationMap f j) j) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  infer_instance

/-- The comparison is cartesian over the affine interior of the base. -/
theorem coverNormalizationInterior_isPullback :
    IsPullback (coverNormalizationInterior f j) ((h (X := X)).fromNormalization ≫ f)
      (coverNormalizationMap f j) j := by
  refine (IsPullback.of_hasPullback _ _).of_iso (coverNormalizationInteriorIso f j).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [coverNormalizationInterior]
  · have H : (coverNormalizationInteriorIso f j).hom ≫ pullback.snd (coverNormalizationMap f j) j =
        (h (X := X)).fromNormalization ≫ f := by
      simp [coverNormalizationInteriorIso, normalizationOpenIso_hom_comp,
        normalizationCompIso_hom_comp]
    rw [Iso.refl_hom, Category.comp_id, ← H]
    simp

#print axioms coverNormalizationInterior_isPullback

end Cover

end

end IgusaFullLevelUniversal
