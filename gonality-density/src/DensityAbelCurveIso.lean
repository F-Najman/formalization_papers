import DensityPicardModularFibreComparison

/-!
# Abel classes under isomorphisms of curves over a base

Pullback by an isomorphism of curves induces an isomorphism of their
relative effective-divisor functors and commutes with the Abel class.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {S : Scheme.{u}} {X Y : Over S}

private abbrev sourceIsoMap (T : Over S) (e : X ⟶ Y) :
    pullback T.hom X.hom ⟶ pullback T.hom Y.hom :=
  pullback.map _ _ _ _ (𝟙 T.left) e.left (𝟙 S) (by simp) (by simp)

private theorem sourceIsoMap_comp {Z : Over S} (T : Over S) (e : X ⟶ Y) (k : Y ⟶ Z) :
    sourceIsoMap T e ≫ sourceIsoMap T k = sourceIsoMap T (e ≫ k) := by
  apply pullback.hom_ext <;> simp [sourceIsoMap, Category.assoc]

private theorem sourceIsoMap_id (T : Over S) :
    sourceIsoMap T (𝟙 X) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [sourceIsoMap]

private def sourceIsoMapIso (T : Over S) (e : X ≅ Y) :
    pullback T.hom X.hom ≅ pullback T.hom Y.hom where
  hom := sourceIsoMap T e.hom
  inv := sourceIsoMap T e.inv
  hom_inv_id := by rw [sourceIsoMap_comp, e.hom_inv_id, sourceIsoMap_id]
  inv_hom_id := by rw [sourceIsoMap_comp, e.inv_hom_id, sourceIsoMap_id]

private theorem isPullback_sourceIsoMap (T : Over S) (e : X ≅ Y) :
    IsPullback (sourceIsoMap T e.hom) (pullback.fst T.hom X.hom)
      (pullback.fst T.hom Y.hom) (𝟙 T.left) := by
  have : IsIso (sourceIsoMap T e.hom) := inferInstanceAs (IsIso (sourceIsoMapIso T e).hom)
  apply IsPullback.of_horiz_isIso
  exact ⟨by simp⟩

variable [IsProper X.hom] [RelativeDimensionLE 1 X.hom] [IsProper Y.hom] [RelativeDimensionLE 1 Y.hom]

private abbrev degreeDivisorFunctor (X : Over S) [IsProper X.hom] [RelativeDimensionLE 1 X.hom]
    (d : ℕ) := (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor

set_option backward.isDefEq.respectTransparency false in
private def degreeDivisorOfSourceIso (e : X ≅ Y) (d : ℕ) (T : Over S)
    (D : (degreeDivisorFunctor Y d).obj (op T)) : (degreeDivisorFunctor X d).obj (op T) := by
  let a := sourceIsoMap T e.hom
  let I := D.val.val
  let f := pullback.fst T.hom Y.hom
  let g := pullback.fst T.hom X.hom
  have hI : I.IsRelativeEffectiveCartier f := D.val.property
  have : Flat (I.subschemeι ≫ f) := hI.flat
  have : IsFinite (I.subschemeι ≫ f) := hI.isFinite
  let h := isPullback_sourceIsoMap T e
  refine ⟨⟨I.comap a, hI.comap_of_isPullback h⟩, ?_⟩
  funext x
  exact (I.finrank_comap_of_isPullback _ _ _ _ h x).trans (congrFun D.property _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Pullback by the curve isomorphism identifies actual relative
effective degree-divisors on all tests. -/
def relativeDivisorSourceIso (e : X ≅ Y) (d : ℕ) :
    degreeDivisorFunctor Y d ≅ degreeDivisorFunctor X d :=
  NatIso.ofComponents (fun T ↦ (Equiv.mk
    (degreeDivisorOfSourceIso e d T.unop)
    (degreeDivisorOfSourceIso e.symm d T.unop)
    (fun D ↦ Subtype.ext (Subtype.ext (by
      change (D.val.val.comap (sourceIsoMap T.unop e.hom)).comap
        (sourceIsoMap T.unop e.inv) = D.val.val
      rw [← Scheme.IdealSheafData.comap_comp, sourceIsoMap_comp, e.inv_hom_id,
        sourceIsoMap_id, Scheme.IdealSheafData.comap_id])))
    (fun D ↦ Subtype.ext (Subtype.ext (by
      change (D.val.val.comap (sourceIsoMap T.unop e.inv)).comap
        (sourceIsoMap T.unop e.hom) = D.val.val
      rw [← Scheme.IdealSheafData.comap_comp, sourceIsoMap_comp, e.hom_inv_id,
        sourceIsoMap_id, Scheme.IdealSheafData.comap_id])))).toIso) (by
    intro T U φ
    apply ConcreteCategory.hom_ext
    intro D
    apply Subtype.ext
    apply Subtype.ext
    change (D.val.val.comap ((Over.pullback Y.hom).map φ.unop).left).comap
        (sourceIsoMap U.unop e.hom) =
      (D.val.val.comap (sourceIsoMap T.unop e.hom)).comap ((Over.pullback X.hom).map φ.unop).left
    simp only [← Scheme.IdealSheafData.comap_comp]
    congr 1
    apply pullback.hom_ext <;> simp [sourceIsoMap, Over.pullback_map_left, Category.assoc])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Under the degree-divisor and Picard isomorphisms given by pullback,
the Abel class is unchanged as a natural transformation. -/
theorem effectiveDivisorPicardClass_sourceIso (e : X ≅ Y) {d : ℕ} {T : Over S}
    (D : (degreeDivisorFunctor Y d).obj (op T)) :
    (relativePicardFppfSheafSourceIso e).hom.hom.app (op T) (effectiveDivisorPicardClass Y.hom D) =
      effectiveDivisorPicardClass X.hom ((relativeDivisorSourceIso e d).hom.app (op T) D) := by
  let D' := degreeDivisorOfSourceIso e d T D
  have hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff Y.hom).mp D.val.property).isEffectiveCartier
  have hD' := ((mem_relativeEffectiveCartierSubfunctor_obj_iff X.hom).mp D'.val.property).isEffectiveCartier
  change (relativePicardFppfSheafPullback e.hom).hom.app (op T)
      (effectiveDivisorPicardClass Y.hom D) = effectiveDivisorPicardClass X.hom D'
  simp only [effectiveDivisorPicardClass, relativePicardFppfSheafPullback_app_mk,
    LineBundleClass.pullback_inv]
  rw [hD.pullback_mk_toInvertibleSheaf (g := sourceIsoMap T e.hom) hD']

#print axioms relativeDivisorSourceIso
#print axioms effectiveDivisorPicardClass_sourceIso

end
end GonalityDensity
