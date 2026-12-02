import DensityMordellLangSubgroup
import DensityCartierProperPullback
import DensityTranslationIntersection
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-!
# Moving horizontal supports by abelian translations

One rational translation of the abelian factor makes every member of a finite
family of horizontal proper closed sets avoid containment in every original
member. The proof works on the carrier of the scheme fibre product.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]
variable {C : Over (Spec (.of k))} (A : AbelianVariety k)

private abbrev Param := 𝟙_ (Over (Spec (.of k)))

private abbrev prodPr : (C ⊗ A.toOver).left ⟶ C.left :=
  pullback.fst C.hom A.toOver.hom

/-- Translate the abelian factor of a product by a rational point. -/
def abelianProductTranslate (a : Param ⟶ A.toOver) : C ⊗ A.toOver ⟶ C ⊗ A.toOver :=
  (𝟙 C) ⊗ₘ (leftTranslation a).hom

private def translationOrbit (z : Param ⟶ C ⊗ A.toOver) : A.toOver ⟶ C ⊗ A.toOver :=
  (leftTranslation (z ≫ snd C A.toOver)).hom ≫
    lift (toUnit A.toOver ≫ z ≫ fst C A.toOver) (𝟙 A.toOver)

private lemma translationOrbit_range (z : Param ⟶ C ⊗ A.toOver) :
    Set.range (translationOrbit A z).left =
      (prodPr A) ⁻¹' {evaluateSection (z ≫ fst C A.toOver)} := by
  let x := z ≫ fst C A.toOver
  let f := productFiber C.hom A.toOver.hom x.left x.w
  let g := (leftTranslation (z ≫ snd C A.toOver)).hom
  have hf : (lift (toUnit A.toOver ≫ x) (𝟙 A.toOver)).left = f := rfl
  have hg : IsIso g.left := by dsimp [g]; infer_instance
  have he : (translationOrbit A z).left = g.left ≫ f := by
    change g.left ≫ (lift (toUnit A.toOver ≫ x) (𝟙 A.toOver)).left = _
    rw [hf]
  rw [he]
  change Set.range (⇑f ∘ ⇑g.left) = _
  rw [Set.range_comp, g.left.surjective.range_eq, Set.image_univ]
  have hfp := isPullback_productFiber C.hom A.toOver.hom x.left x.w
  rw [Scheme.Pullback.range_fst_of_isPullback hfp]
  congr 1
  exact Set.range_eq_singleton (fun p ↦ congrArg x.left (Subsingleton.elim p _))

private lemma comp_translationOrbit (z : Param ⟶ C ⊗ A.toOver)
    (a : Param ⟶ A.toOver) :
    a ≫ translationOrbit A z = z ≫ abelianProductTranslate A a := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [translationOrbit, abelianProductTranslate, Category.assoc]
  · simpa [translationOrbit, abelianProductTranslate, Category.assoc, MonObj.comp_mul] using
      (mul_comm (z ≫ snd C A.toOver) a)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_rational_translation_avoiding_assigned_closed_sets
    [IsAlgClosed k] {idx tgt : Type*} [Finite idx] [Finite tgt]
    (z : idx → (Param ⟶ C ⊗ A.toOver)) (Z : tgt → Set (C ⊗ A.toOver).left)
    (hclosed : ∀ j, IsClosed (Z j))
    (hpoint : ∀ i j, evaluateSection (z i ≫ fst C A.toOver) ∈ (prodPr A) '' (Z j)ᶜ) :
    ∃ a : Param ⟶ A.toOver, ∀ i j, (abelianProductTranslate A a).left
      (evaluateSection (z i)) ∉ Z j := by
  let V (i : idx) (j : tgt) : Set A.toOver.left := (translationOrbit A (z i)).left ⁻¹' (Z j)ᶜ
  have hVopen (i : idx) (j : tgt) : IsOpen (V i j) :=
    (hclosed j).isOpen_compl.preimage (translationOrbit A (z i)).left.continuous
  have hVne (i : idx) (j : tgt) : (V i j).Nonempty := by
    obtain ⟨v, hv, he⟩ := hpoint i j
    have hr : v ∈ Set.range (translationOrbit A (z i)).left := by
      rw [translationOrbit_range]
      exact he
    obtain ⟨w, rfl⟩ := hr
    exact ⟨w, hv⟩
  let W : Set A.toOver.left := ⋂ p : idx × tgt, V p.1 p.2
  have hW : IsOpen W := isOpen_iInter_of_finite fun p ↦ hVopen p.1 p.2
  have hWne : W.Nonempty := by
    refine ⟨genericPoint A.toScheme, Set.mem_iInter.mpr fun p ↦ ?_⟩
    exact ((genericPoint_spec A.toScheme).mem_open_set_iff
      (hVopen p.1 p.2)).mpr (by simpa using hVne p.1 p.2)
  obtain ⟨a₀, ha₀, haW⟩ := hW.isLocallyClosed.exists_rationalPoint_mem A.toOver.hom hWne
  let a : Param ⟶ A.toOver := Over.homMk a₀ ha₀
  refine ⟨a, fun i j ↦ ?_⟩
  have havoid : (translationOrbit A (z i)).left (evaluateSection a) ∉ Z j :=
    Set.mem_iInter.mp haW (i, j)
  simpa only [← evaluateSection_comp, comp_translationOrbit] using havoid


set_option backward.isDefEq.respectTransparency false in
/-- A single rational translation moves each horizontal support off every given
proper closed support. This applies to the irreducible components of a horizontal
effective divisor. -/
theorem exists_abelianProductTranslate_not_subset
    [IsAlgClosed k] [IrreducibleSpace C.left] [LocallyOfFiniteType C.hom]
    [UniversallyOpen A.toOver.hom]
    {idx : Type*} [Finite idx] (Z : idx → Set (C ⊗ A.toOver).left)
    (hclosed : ∀ i, IsClosed (Z i)) (hproper : ∀ i, (Z i)ᶜ.Nonempty)
    (horiz : ∀ i, Dense ((prodPr A) '' Z i)) :
    ∃ a : Param ⟶ A.toOver, ∀ i j, ∃ z ∈ Z i,
      (abelianProductTranslate A a).left z ∉ Z j := by
  let π := prodPr (C := C) A
  let U : Set C.left := ⋂ j, π '' (Z j)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun j ↦
    π.isOpenMap _ (hclosed j).isOpen_compl
  have hUne : U.Nonempty := by
    refine ⟨genericPoint C.left, Set.mem_iInter.mpr fun j ↦ ?_⟩
    exact ((genericPoint_spec C.left).mem_open_set_iff
      (π.isOpenMap _ (hclosed j).isOpen_compl)).mpr (by simpa using (hproper j).image π)
  have hex (i : idx) : ∃ z : Param ⟶ C ⊗ A.toOver,
      evaluateSection z ∈ Z i ∧ π (evaluateSection z) ∈ U := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hvU⟩ := (horiz i).exists_mem_open hU hUne
    have hL : IsLocallyClosed (Z i ∩ π ⁻¹' U) :=
      (hclosed i).isLocallyClosed.inter (hU.preimage π.continuous).isLocallyClosed
    have : LocallyOfFiniteType (C ⊗ A.toOver).hom := by
      change LocallyOfFiniteType (π ≫ C.hom)
      infer_instance
    obtain ⟨z, hz, hzT⟩ := hL.exists_rationalPoint_mem (C ⊗ A.toOver).hom ⟨v, hv, hvU⟩
    exact ⟨Over.homMk z hz, hzT⟩
  choose z hz hπz using hex
  obtain ⟨a, ha⟩ := exists_rational_translation_avoiding_assigned_closed_sets A z Z hclosed
    (fun i j ↦ Set.mem_iInter.mp (hπz i) j)
  exact ⟨a, fun i j ↦ ⟨_, hz i, ha i j⟩⟩

@[simp]
theorem abelianProductTranslate_left (a : Param ⟶ A.toOver) :
    (abelianProductTranslate (C := C) A a).left = productGroupTranslation C.hom A.toOver a := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A rational translate pulls back to a Cartier divisor on a possibly
nonreduced Cohen–Macaulay test scheme if every rational fibre contains a point
off the ambient divisor. The test scheme may be a Cartier cut of a surface. -/
theorem exists_translation_effectiveCartier_pullback
    [IsAlgClosed k] {T : Scheme.{u}} [IsNoetherian T] [T.IsCohenMacaulay]
    (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (f : T ⟶ (C ⊗ A.toOver).left) (hf : f ≫ (C ⊗ A.toOver).hom = t)
    {I : (C ⊗ A.toOver).left.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hFibre : ∀ x : Param ⟶ C,
      evaluateSection x ∈ (prodPr A) '' (I.support : Set (C ⊗ A.toOver).left)ᶜ) :
    ∃ a : Param ⟶ A.toOver, (I.comap (f ≫ productGroupTranslation C.hom A.toOver a)).IsEffectiveCartier := by
  classical
  let idx := irreducibleComponents T
  let : Finite idx :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := T)).to_subtype
  have hPts (K : idx) : ∃ p : Param ⟶ Over.mk t, evaluateSection p ∈ K.val := by
    obtain ⟨p, hp, hpK⟩ := (isClosed_of_mem_irreducibleComponents K.val K.property).isLocallyClosed
      |>.exists_rationalPoint_mem t K.property.1.nonempty
    exact ⟨Over.homMk p hp, hpK⟩
  choose p hp using hPts
  let F : Over.mk t ⟶ C ⊗ A.toOver := Over.homMk f hf
  let z (K : idx) := p K ≫ F
  let Z (_ : Unit) := (I.support : Set (C ⊗ A.toOver).left)
  obtain ⟨a, ha⟩ := exists_rational_translation_avoiding_assigned_closed_sets A z Z
    (fun _ ↦ I.support.isClosed) (fun K _ ↦ hFibre (z K ≫ fst C A.toOver))
  refine ⟨a, hI.comap_of_avoids_irreducibleComponents _ fun K hK ↦ ?_⟩
  refine ⟨evaluateSection (p ⟨K, hK⟩), hp ⟨K, hK⟩, ?_⟩
  rw [← SetLike.mem_coe]
  simpa only [z, F, Z, Over.homMk_left, evaluateSection_comp, abelianProductTranslate_left,
    Scheme.Hom.comp_apply]
    using! ha ⟨K, hK⟩ ()

set_option backward.isDefEq.respectTransparency false in
/-- The weighted self-intersection is nonnegative on a supplied integral
surface section with nonempty Cohen–Macaulay cut, provided every rational
fibre of the ambient product contains a point outside the divisor. -/
theorem weightedEulerIntersectionNumber_self_nonneg_of_fibre_avoidance
    [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (.of k))]
    [Y.IsProjectiveOver k]
    (j : Y ⟶ (C ⊗ A.toOver).left)
    (hj : j ≫ (C ⊗ A.toOver).hom = Y ↘ Spec (.of k))
    (hProjA : @Scheme.IsProjectiveOver k _ A.toOver.left ⟨A.toOver.hom⟩)
    (hdim : topologicalKrullDim Y ≤ 2)
    (projectiveAmbient : @Scheme.IsProjectiveOver k _ (C ⊗ A.toOver).left
      ⟨(C ⊗ A.toOver).hom⟩)
    (H : LineBundleClass (C ⊗ A.toOver).left) (n : ℕ)
    (flag : HasPolarizedCartierFlag H j n)
    {I : (C ⊗ A.toOver).left.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hOriginal : (I.comap j).IsEffectiveCartier)
    (hCut : topologicalKrullDim (I.comap j).subscheme ≤ 1)
    [IsNoetherian (I.comap j).subscheme] [(I.comap j).subscheme.IsCohenMacaulay]
    [Nonempty (I.comap j).subscheme]
    (hFibre : ∀ x : Param ⟶ C,
      evaluateSection x ∈ (prodPr A) '' (I.support : Set (C ⊗ A.toOver).left)ᶜ) :
    let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    0 ≤ @weightedEulerIntersectionNumber k _ (C ⊗ A.toOver).left
      ⟨(C ⊗ A.toOver).hom⟩ projectiveAmbient H Z Z n := by
  let J := I.comap j
  let t := J.subschemeι ≫ (Y ↘ Spec (.of k))
  let f := J.subschemeι ≫ j
  have : LocallyOfFiniteType t := inferInstanceAs (LocallyOfFiniteType
    (J.subschemeι ≫ (Y ↘ Spec (.of k))))
  obtain ⟨a, ha⟩ := exists_translation_effectiveCartier_pullback A t f
    (by simp only [f, t, Category.assoc, hj]) hI hFibre
  let fₐ := j ≫ productGroupTranslation C.hom A.toOver a
  have hProper : ((I.comap fₐ).comap J.subschemeι).IsEffectiveCartier := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc]
    exact ha
  obtain ⟨x, hx⟩ := hProper.dense_support_compl.nonempty
  have hx' : fₐ (J.subschemeι x) ∉ I.support := by
    change x ∉ (((I.comap fₐ).comap J.subschemeι).support : Set J.subscheme) at hx
    simpa only [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Set.mem_preimage,
      SetLike.mem_coe] using! hx
  have hTranslated : (I.comap fₐ).IsEffectiveCartier := hI.comap_of_isIntegral fₐ <|
    (genericPoint_spec Y).specializes (Set.mem_univ (J.subschemeι x)) |>.mem_open
      (I.support.isClosed.isOpen_compl.preimage fₐ.continuous) hx'
  exact weightedEulerIntersectionNumber_self_nonneg_of_proper_group_translate C.hom A.toOver j
    hj hProjA hdim projectiveAmbient H n flag a hI hOriginal hCut hTranslated hProper


end

end GonalityDensity

#print axioms GonalityDensity.exists_abelianProductTranslate_not_subset

#print axioms GonalityDensity.exists_translation_effectiveCartier_pullback

#print axioms GonalityDensity.weightedEulerIntersectionNumber_self_nonneg_of_fibre_avoidance
