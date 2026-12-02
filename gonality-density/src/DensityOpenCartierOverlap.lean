import DensityCommonOverlapSlice
import DensityCommonProductSurfaces
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Gluing proper Cartier overlaps on the common slice

The local assertions of Cartier properness on the surface components give
Cartier properness on the full sliced divisor, also when it is nonreduced.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- If a second divisor and its restriction to the first divisor are Cartier
on an open covering family, they are Cartier on the two full schemes. -/
theorem isEffectiveCartier_overlap_of_openFamily {Y : Scheme.{u}} {ι : Type v}
    {Y' : ι → Scheme.{u}} (j : ∀ t, Y' t ⟶ Y)
    (hOpen : ∀ t, IsOpenImmersion (j t))
    (hCover : ∀ y : Y, ∃ t, y ∈ Set.range (j t))
    (I J : Y.IdealSheafData)
    (h : ∀ t, (J.comap (j t)).IsEffectiveCartier ∧
      ((J.comap (j t)).comap (I.comap (j t)).subschemeι).IsEffectiveCartier) :
    J.IsEffectiveCartier ∧ (J.comap I.subschemeι).IsEffectiveCartier := by
  refine ⟨isEffectiveCartier_of_forall_exists_isOpenImmersion J fun y ↦ ?_,
    isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun y ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hCover y
    exact ⟨_, j t, hOpen t, ht, (h t).1⟩
  obtain ⟨t, ht⟩ := hCover (I.subschemeι y)
  let It := I.comap (j t)
  let g := subschemeMap It I (j t) (I.le_map_comap (j t))
  have hPb : IsPullback It.subschemeι g (j t) I.subschemeι :=
    I.isPullback_comap_subschemeι (j t)
  have hg : IsOpenImmersion g := MorphismProperty.of_isPullback hPb (hOpen t)
  refine ⟨_, g, hg, ?_, ?_⟩
  · rw [Scheme.Pullback.range_fst_of_isPullback hPb.flip]
    exact ht
  · rw [← comap_comp, ← hPb.w, comap_comp]
    exact (h t).2

set_option backward.isDefEq.respectTransparency false in
/-- The clopen components of the parameter give an open cover by products,
so the component intersections glue to actual Cartier overlaps. -/
theorem isEffectiveCartier_overlap_of_product_clopen {C B S : Scheme.{u}}
    (c : C ⟶ S) (b : B ⟶ S) {ι : Type u} (U : ι → B.Opens)
    (hCover : ⨆ t, U t = ⊤) (I J : (pullback c b).IdealSheafData)
    (h : ∀ t,
      let j := productClopenComponentMap c b (U t)
      (J.comap j).IsEffectiveCartier ∧
        ((J.comap j).comap (I.comap j).subschemeι).IsEffectiveCartier) :
    J.IsEffectiveCartier ∧ (J.comap I.subschemeι).IsEffectiveCartier := by
  let j (t : ι) := productClopenComponentMap c b (U t)
  let e (t : ι) := productClopenComponentIso c b (U t)
  have he (t : ι) : (e t).hom ≫ (pullback.snd c b ⁻¹ᵁ U t).ι = j t :=
    productClopenComponentIso_hom_ι c b (U t)
  refine isEffectiveCartier_overlap_of_openFamily j (fun t ↦ ?_) (fun y ↦ ?_) I J h
  · rw [← he t]
    infer_instance
  · obtain ⟨t, ht⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top (pullback.snd c b y))
    refine ⟨t, ?_⟩
    rw [← he t]
    change y ∈ Set.range (⇑(pullback.snd c b ⁻¹ᵁ U t).ι ∘ ⇑(e t).hom)
    rw [Set.range_comp, (e t).hom.surjective.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]
    exact ht

/-- Flat restriction preserves a Cartier overlap on the first divisor. -/
theorem isEffectiveCartier_overlap_comap_of_flat {X Y : Scheme.{u}}
    {I J : X.IdealSheafData} (j : Y ⟶ X) [Flat j]
    (h : (J.comap I.subschemeι).IsEffectiveCartier) :
    ((J.comap j).comap (I.comap j).subschemeι).IsEffectiveCartier := by
  let It := I.comap j
  let g := subschemeMap It I j (I.le_map_comap j)
  have hPb : IsPullback It.subschemeι g j I.subschemeι := I.isPullback_comap_subschemeι j
  have : Flat g := MorphismProperty.of_isPullback hPb inferInstance
  have h' := h.comap g
  rwa [← comap_comp, ← hPb.w, comap_comp] at h'

#print axioms isEffectiveCartier_overlap_comap_of_flat
#print axioms isEffectiveCartier_overlap_of_openFamily
#print axioms isEffectiveCartier_overlap_of_product_clopen

end GonalityDensity
