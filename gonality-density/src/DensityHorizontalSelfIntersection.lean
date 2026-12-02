import DensityProperTranslate
import DensityCartierSliceProperness
import DensityHorizontalFibreComplement

/-!
# Nonnegative self-intersection on the product sections

For each integral surface section, a finite, surjective horizontal Cartier
divisor gives a nonempty Cohen–Macaulay cut. Translating the ambient divisor
properly computes its self-intersection on that section. The choice of
translation may depend on the component of a disconnected common slice.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme Scheme.IdealSheafData

variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Over (Spec (.of k))} (A : AbelianVariety k)

private abbrev ambientProduct (C : Over (Spec (.of k))) (A : AbelianVariety k) :=
  (C ⊗ A.toOver).left

local notation "X" => ambientProduct C A
local notation "c" => C.hom
local notation "a" => A.toOver.hom
local notation "p" => pullback.fst c a
local notation "q" => pullback.snd c a

set_option backward.isDefEq.respectTransparency false in
/-- The self-intersection of an ambient effective Cartier divisor on an
integral projective surface section is nonnegative if every rational
fibre of the ambient divisor misses some point. -/
theorem classIntersectionNumber_self_nonneg_of_fibre_avoidance_on_section
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (.of k))]
    [Y.IsProjectiveOver k] [Y.IsCohenMacaulay]
    (j : Y ⟶ X) (hj : j ≫ (C ⊗ A.toOver).hom = Y ↘ Spec (.of k))
    (hProjA : @Scheme.IsProjectiveOver k _ A.toOver.left ⟨a⟩)
    (hdim : topologicalKrullDim Y ≤ 2)
    {I : (X).IdealSheafData} (hI : I.IsEffectiveCartier)
    (hOriginal : (I.comap j).IsEffectiveCartier)
    (hCut : topologicalKrullDim (I.comap j).subscheme ≤ 1)
    [Nonempty (I.comap j).subscheme]
    (hFibre : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ C,
      evaluateSection x ∈ (p) '' (I.support : Set X)ᶜ) :
    let Z := LineBundleClass.pullback j (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    0 ≤ Chow.classIntersectionNumber k Y Z Z := by
  let J := I.comap j
  let t := J.subschemeι ≫ (Y ↘ Spec (.of k))
  let f := J.subschemeι ≫ j
  have : LocallyOfFiniteType t := inferInstanceAs (LocallyOfFiniteType
    (J.subschemeι ≫ (Y ↘ Spec (.of k))))
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have : IsNoetherian J.subscheme := isNoetherian_of_finiteType J.subschemeι
  have : J.subscheme.IsCohenMacaulay := isCohenMacaulay_effectiveCartier_subscheme hOriginal
  obtain ⟨x, hx⟩ := exists_translation_effectiveCartier_pullback A t f
    (by simp only [f, t, Category.assoc, hj]) hI hFibre
  let j' := j ≫ productGroupTranslation c A.toOver x
  have hProper : ((I.comap j').comap J.subschemeι).IsEffectiveCartier := by
    rw [← comap_comp, ← Category.assoc]
    exact hx
  obtain ⟨y, hy⟩ := hProper.dense_support_compl.nonempty
  have hy' : j' (J.subschemeι y) ∉ I.support := by
    change y ∉ (((I.comap j').comap J.subschemeι).support : Set J.subscheme) at hy
    simpa only [support_comap, Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe] using! hy
  have hTranslated : (I.comap j').IsEffectiveCartier := hI.comap_of_isIntegral j' <|
    (genericPoint_specializes (J.subschemeι y)).mem_open
      (I.support.isClosed.isOpen_compl.preimage j'.continuous) hy'
  let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  have hEq := classIntersectionNumber_productTranslation_eq c A.toOver j hj hProjA hdim Z Z 1 x
  rw [productGroupTranslation_one, Category.comp_id] at hEq
  change 0 ≤ Chow.classIntersectionNumber k Y (LineBundleClass.pullback j Z)
    (LineBundleClass.pullback j Z)
  rw [hEq]
  change 0 ≤ Chow.classIntersectionNumber k Y
    (LineBundleClass.pullback j Z) (LineBundleClass.pullback j' Z)
  dsimp only [Z]
  rw [LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
    hI.pullback_mk_toInvertibleSheaf hOriginal, hI.pullback_mk_toInvertibleSheaf hTranslated,
    classIntersectionNumber_eq_weightedLengths_of_cartier_intersection hOriginal hCut
      hTranslated hProper]
  apply finsum_nonneg
  intro z
  unfold weightedSurfaceStalkOrder
  positivity

set_option backward.isDefEq.respectTransparency false in
/-- A horizontal divisor with finite surjective parameter projection has
nonnegative self-intersection on every integral product surface section.
No separate reducedness condition on the sliced divisor is needed. -/
theorem classIntersectionNumber_self_nonneg_of_horizontal_on_section
    [IsSeparated c] [Nontrivial C.left] {Y B : Scheme.{u}} [Nonempty B]
    [IsIntegral Y] [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] [Y.IsCohenMacaulay]
    (j : Y ⟶ X) (hj : j ≫ (C ⊗ A.toOver).hom = Y ↘ Spec (.of k))
    (hProjA : @Scheme.IsProjectiveOver k _ A.toOver.left ⟨a⟩)
    {r : Y ⟶ B} {i : B ⟶ A.toOver.left} (hPb : IsPullback j r q i)
    (hYdim : topologicalKrullDim Y ≤ 2) (hBdim : topologicalKrullDim B ≤ 1)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q) [IsFinite (I.subschemeι ≫ q)]
    [Surjective (I.subschemeι ≫ q)]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme,
      Dense ((I.subschemeι ≫ p) '' closure {z})) :
    let Z := LineBundleClass.pullback j (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
    0 ≤ Chow.classIntersectionNumber k Y Z Z := by
  let J := I.comap j
  let f := J.subschemeι ≫ r
  let e := subschemeMap J I j (I.le_map_comap j)
  have hsq : IsPullback e f (I.subschemeι ≫ q) i := I.isPullback_subschemeMap_comap _ hPb
  have : IsFinite f := MorphismProperty.of_isPullback hsq inferInstance
  have : Surjective f := MorphismProperty.of_isPullback hsq inferInstance
  have : Nonempty J.subscheme := (inferInstance : Surjective f).surj.nonempty
  have hOrig := (hI.comap_of_isPullback hPb).isEffectiveCartier
  have hdim : topologicalKrullDim J.subscheme ≤ 1 := f.topologicalKrullDim_le.trans hBdim
  apply classIntersectionNumber_self_nonneg_of_fibre_avoidance_on_section A j hj hProjA
    hYdim hI.isEffectiveCartier hOrig hdim
  intro x
  obtain ⟨z, hz⟩ := exists_productFiber_point_notMem_support_of_horizontal
    c a I hHorizontal x.left x.w
  refine ⟨productFiber c a x.left x.w z, hz, ?_⟩
  change (productFiber c a x.left x.w ≫ p) z = x.left (IsLocalRing.closedPoint k)
  simp only [productFiber, pullback.lift_fst, Scheme.Hom.comp_apply]
  exact congrArg (fun y : Spec (.of k) ↦ x.left y) (Subsingleton.elim _ _)

end
end GonalityDensity

#print axioms GonalityDensity.classIntersectionNumber_self_nonneg_of_fibre_avoidance_on_section
#print axioms GonalityDensity.classIntersectionNumber_self_nonneg_of_horizontal_on_section
