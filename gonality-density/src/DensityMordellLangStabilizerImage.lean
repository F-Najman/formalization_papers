import DensityMordellLangGroundFieldDifference
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Translation stabilizer of a quotient image

Over an algebraically closed field, the translation stabilizer of the image
of a closed subset is the image of its stabilizer if the geometric kernel is
contained in the latter.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
private theorem section_lifts_of_mem_range {X Y : Over B}
    (f : X ⟶ Y) [LocallyOfFiniteType f.left] (s : U ⟶ Y)
    (hs : evaluateSection s ∈ Set.range f.left) : ∃ t : U ⟶ X, t ≫ f = s := by
  obtain ⟨a, ha⟩ := (Scheme.Hom.exists_comp_eq_iff_mem_range f.left s.left).mpr hs
  let q : U ⟶ X := Over.homMk a (by rw [← f.w, ← Category.assoc, ha, s.w])
  exact ⟨q, Over.OverMorphism.ext ha⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_section_mem_closedImage_iff {J A : AbelianVariety k}
    (q : J.toOver ⟶ A.toOver) [LocallyOfFiniteType q.left] (Z : Set J.toScheme)
    (hZ : IsClosed Z) (s : U ⟶ A.toOver) :
    evaluateSection s ∈ q.left '' Z ↔
      ∃ a : U ⟶ J.toOver, evaluateSection a ∈ Z ∧ a ≫ q = s := by
  constructor
  · let I := Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩
    let X : Over B := Over.mk (I.subschemeι ≫ J.toOver.hom)
    let i : X ⟶ J.toOver := Over.homMk I.subschemeι rfl
    have hi : Set.range i.left = Z := by
      change Set.range I.subschemeι = Z
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    have : LocallyOfFiniteType (i ≫ q).left := by rw [Over.comp_left]; infer_instance
    intro hs
    have h : evaluateSection s ∈ Set.range (i ≫ q).left := by
      rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hi]
      exact hs
    obtain ⟨t, ht⟩ := section_lifts_of_mem_range (i ≫ q) s h
    exact ⟨t ≫ i, by rw [← hi, evaluateSection_comp]; exact Set.mem_range_self _, by rwa [Category.assoc]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨evaluateSection a, ha, (evaluateSection_comp a q).symm⟩

/-- A rational point in the image of a closed subset over an algebraically
closed field has a rational lift in that subset. -/
theorem exists_section_in_closedImage_iff {J A : AbelianVariety k}
    (q : J.toOver ⟶ A.toOver) [LocallyOfFiniteType q.left] (Z : Set J.toScheme)
    (hZ : IsClosed Z) (s : U ⟶ A.toOver) :
    evaluateSection s ∈ q.left '' Z ↔
      ∃ a : U ⟶ J.toOver, evaluateSection a ∈ Z ∧ a ≫ q = s :=
  exists_section_mem_closedImage_iff q Z hZ s

private theorem translates_all_iff_mem_stabilizer (J : AbelianVariety k)
    (Z : Set J.toScheme) (hZ : IsClosed Z) (a : U ⟶ J.toOver) :
    (∀ z : U ⟶ J.toOver, evaluateSection z ∈ Z → evaluateSection (a * z) ∈ Z) ↔
      a ∈ rationalTranslationStabilizer J Z := by
  obtain ⟨S, hS⟩ := exists_finite_rational_translation_stabilizer_tests J Z hZ
    (closure_inter_rationalPointSet_eq_of_isAlgClosed J Z hZ)
  constructor
  · intro h
    exact (hS a).mp fun z _ ↦ h z.val z.property
  · intro ha z hz
    have h : rationalTranslate J a Z = Z := ha
    have hmem : evaluateSection (a * z) ∈ rationalTranslate J a Z := by
      refine ⟨evaluateSection z, hz, ?_⟩
      simp [← evaluateSection_comp]
    exact h ▸ hmem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The full geometric stabilizer of the quotient image is the actual image of
the geometric stabilizer before quotienting. -/
theorem translationStabilizerLocus_image_eq_of_geometric_kernel_le
    {J A : AbelianVariety k} (q : J.toOver ⟶ A.toOver) [IsMonHom q] [Surjective q.left]
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hKernel : ∀ a : U ⟶ J.toOver, a ≫ q = 1 → a ∈ rationalTranslationStabilizer J Z) :
    translationStabilizerLocus A (q.left '' Z) = q.left '' translationStabilizerLocus J Z := by
  have hProper : IsProper q.left := by
    have : IsProper (q.left ≫ A.toOver.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp q.left A.toOver.hom
  let W := q.left '' Z
  have hW : IsClosed W := q.left.isClosedMap _ hZ
  let F : (U ⟶ J.toOver) →* (U ⟶ A.toOver) := IsMonHom.monoidHom q U
  have hSat (a : U ⟶ J.toOver) (ha : evaluateSection (a ≫ q) ∈ W) :
      evaluateSection a ∈ Z := by
    obtain ⟨t, ht, htq⟩ := (exists_section_mem_closedImage_iff q Z hZ _).mp ha
    have hq : (a / t) ≫ q = 1 := by
      change F (a / t) = 1
      rw [map_div]
      exact div_eq_one.mpr htq.symm
    have hkt := (translates_all_iff_mem_stabilizer J Z hZ (a / t)).mpr (hKernel _ hq) t ht
    rwa [div_mul_cancel] at hkt
  have hMap (a : U ⟶ J.toOver) (ha : a ∈ rationalTranslationStabilizer J Z) :
      (a ≫ q) ∈ rationalTranslationStabilizer A W := by
    apply (translates_all_iff_mem_stabilizer A W hW _).mp
    intro b hb
    obtain ⟨t, ht, rfl⟩ := (exists_section_mem_closedImage_iff q Z hZ b).mp hb
    apply (exists_section_mem_closedImage_iff q Z hZ _).mpr
    exact ⟨a * t, (translates_all_iff_mem_stabilizer J Z hZ a).mpr ha t ht, map_mul F a t⟩
  have hLift (a : U ⟶ J.toOver) (ha : (a ≫ q) ∈ rationalTranslationStabilizer A W) :
      a ∈ rationalTranslationStabilizer J Z := by
    apply (translates_all_iff_mem_stabilizer J Z hZ a).mp
    intro t ht
    apply hSat
    have hm : (a * t) ≫ q = (a ≫ q) * (t ≫ q) := map_mul F a t
    rw [hm]
    exact (translates_all_iff_mem_stabilizer A W hW _).mpr ha (t ≫ q)
      (⟨evaluateSection t, ht, (evaluateSection_comp t q).symm⟩)
  let C := translationStabilizerLocus J Z
  let D := translationStabilizerLocus A W
  have hC : IsClosed C := isClosed_translationStabilizerLocus J Z hZ
  have hD : IsClosed D := isClosed_translationStabilizerLocus A W hW
  have hIm : IsClosed (q.left '' C) := q.left.isClosedMap _ hC
  have hMC : ∀ a : U ⟶ J.toOver, evaluateSection a ∈ C ↔ a ∈ rationalTranslationStabilizer J Z :=
    eval_mem_translationStabilizerLocus_iff J Z hZ (closure_inter_rationalPointSet_eq_of_isAlgClosed J Z hZ)
  have hMD : ∀ a : U ⟶ A.toOver, evaluateSection a ∈ D ↔ a ∈ rationalTranslationStabilizer A W :=
    eval_mem_translationStabilizerLocus_iff A W hW (closure_inter_rationalPointSet_eq_of_isAlgClosed A W hW)
  change D = q.left '' C
  rw [← closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hD,
    ← closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hIm]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, a, rfl⟩
    refine ⟨?_, a, rfl⟩
    obtain ⟨b, rfl⟩ := section_lifts_of_mem_range q a (Set.range_eq_univ.mpr q.left.surjective ▸ Set.mem_univ _)
    exact ⟨evaluateSection b, (hMC b).mpr (hLift b ((hMD _).mp hx)), (evaluateSection_comp b q).symm⟩
  · rintro ⟨hx, a, rfl⟩
    refine ⟨?_, a, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (exists_section_mem_closedImage_iff q C hC a).mp hx
    exact (hMD _).mpr (hMap b ((hMC _).mp hb))

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism killing the abelian identity component has finite image on
all components of the stabilizer group. -/
theorem finite_range_of_kills_abelian_identityComponent {P : Over B} [GrpObj P]
    [LocallyOfFiniteType P.hom] [LocallyConnectedSpace P.left] [IsNoetherian P.left]
    {A C : AbelianVariety k} (i : C.toOver ⟶ P)
    (hi : Set.range i.left = connectedComponent (evaluateSection η[P]))
    (p : P ⟶ A.toOver) [IsMonHom p] (hp : i ≫ p = 1) : (Set.range p.left).Finite := by
  have : Subsingleton (U).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hOne : (Set.range (1 : C.toOver ⟶ A.toOver).left).Subsingleton := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [CategoryTheory.Hom.one_def, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  have hImage (z : P.left) : (p.left '' connectedComponent z).Subsingleton := by
    obtain ⟨a, ha, hz⟩ := isClosed_connectedComponent.isLocallyClosed.exists_rationalPoint_mem P.hom
      (s := connectedComponent z) ⟨z, mem_connectedComponent⟩
    let s : U ⟶ P := Over.homMk a ha
    have hm : evaluateSection s ∈ connectedComponent z := hz
    rw [connectedComponent_eq hm, ← range_leftTranslation_comp_of_connectedComponent i hi s]
    have he : (i ≫ (leftTranslation s).hom) ≫ p = (i ≫ p) ≫ (leftTranslation (s ≫ p)).hom := by
      rw [Category.assoc, leftTranslation_hom_comp, ← Category.assoc]
    rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, ← Over.comp_left, he, hp,
      Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact hOne.image _
  let Components := ConnectedComponents P.left
  have hF (c : Components) : (p.left '' (c.opens : Set P.left)).Finite := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [ConnectedComponents.coe_opens_mk]
    exact (hImage z).finite
  apply (Set.finite_iUnion hF).subset
  rintro _ ⟨z, rfl⟩
  refine Set.mem_iUnion.mpr ⟨ConnectedComponents.mk z, z, ?_, rfl⟩
  exact ConnectedComponents.mem_opens.mpr rfl

end
end GonalityDensity

#print axioms GonalityDensity.translationStabilizerLocus_image_eq_of_geometric_kernel_le

#print axioms GonalityDensity.finite_range_of_kills_abelian_identityComponent
