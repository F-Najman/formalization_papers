import DensityMordellLangGroundFieldDifference
import TauCeti.AlgebraicGeometry.Geometrically.Reduced

/-!
# Descent of the geometric translation stabilizer

A rationally dense subvariety admits a reduced stabilizer over the ground field
whose geometric points are exactly the setwise geometric stabilizer.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

local notation "Bk" => Spec (CommRingCat.of k)
local notation "Bl" => Spec (CommRingCat.of L)
local notation "Uk" => 𝟙_ (Over Bk)
local notation "Ul" => 𝟙_ (Over Bl)
local notation "g" => Spec.algebraMap k L
local notation "TL" => Functor.obj (Over.map (Spec.algebraMap k L)) Ul
local notation "GE[" J "]" => GroupScheme.baseChangePointMulEquiv
  (Spec.algebraMap k L) (Grp.mk (AbelianVariety.toOver J)) Ul

set_option backward.isDefEq.respectTransparency false in
private theorem projection_evaluateSection (J : AbelianVariety k)
    (a : Ul ⟶ (J.baseChange L).toOver) :
    abelianBaseChangeProjection (L := L) J (evaluateSection a) =
      (GE[J] a).left (IsLocalRing.closedPoint L) := by
  rw [GroupScheme.baseChangePointMulEquiv_apply_left, Scheme.Hom.comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem projection_evaluateSection_mul_ground (J : AbelianVariety k)
    (a : Ul ⟶ (J.baseChange L).toOver) (s : Uk ⟶ J.toOver) :
    abelianBaseChangeProjection (L := L) J
      (evaluateSection (a * abelianSectionBaseChange J s)) =
      (leftTranslation s).hom.left (abelianBaseChangeProjection (L := L) J (evaluateSection a)) := by
  have hs : GE[J] (abelianSectionBaseChange J s) = toUnit TL ≫ s := by
    rw [abelianSectionBaseChange_eq_mulEquiv, MulEquiv.apply_symm_apply]
  have hmul : GE[J] (a * abelianSectionBaseChange J s) = GE[J] a ≫ (leftTranslation s).hom := by
    rw [map_mul, hs, comp_leftTranslation_hom, mul_comm]
  rw [projection_evaluateSection, hmul, Over.comp_left, Scheme.Hom.comp_apply, ← projection_evaluateSection]

/-- Simultaneous incidence of the translates of all ground-field rational points
of the closed subset. -/
def groundTranslationLocus (J : AbelianVariety k) (Z : Set J.toScheme) : Set J.toScheme :=
  ⋂ s : {s : Uk ⟶ J.toOver // evaluateSection s ∈ Z}, (leftTranslation s.val).hom.left ⁻¹' Z

/-- The incidence locus is closed. -/
theorem isClosed_groundTranslationLocus (J : AbelianVariety k) (Z : Set J.toScheme)
    (hZ : IsClosed Z) : IsClosed (groundTranslationLocus J Z) :=
  isClosed_iInter fun s ↦ hZ.preimage (leftTranslation s.val).hom.left.continuous

/-- For a rationally dense closed subset, the incidence locus on the ground
field pulls back to the entire geometric stabilizer. -/
theorem preimage_groundTranslationLocus_eq_geometric [IsAlgClosed L]
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hDense : closure (Z ∩ rationalPointSet J.toOver) = Z) :
    abelianBaseChangeProjection (L := L) J ⁻¹' groundTranslationLocus J Z =
      translationStabilizerLocus (J.baseChange L) (abelianBaseChangeProjection (L := L) J ⁻¹' Z) := by
  let p := abelianBaseChangeProjection (L := L) J
  let ZL := p ⁻¹' Z
  let C := p ⁻¹' groundTranslationLocus J Z
  let CL := translationStabilizerLocus (J.baseChange L) ZL
  have hZL : IsClosed ZL := hZ.preimage p.continuous
  have hCL : IsClosed CL := isClosed_translationStabilizerLocus _ _ hZL
  have hC : IsClosed C := (isClosed_groundTranslationLocus _ _ hZ).preimage p.continuous
  obtain ⟨S, hS⟩ := exists_finite_geometric_stabilizer_tests_ground_points (L := L) J Z hZ hDense
  have hPoint (a : Ul ⟶ (J.baseChange L).toOver) :
      evaluateSection a ∈ C ↔ a ∈ rationalTranslationStabilizer (J.baseChange L) ZL := by
    change p (evaluateSection a) ∈ groundTranslationLocus J Z ↔ _
    rw [groundTranslationLocus, Set.mem_iInter]
    constructor
    · intro ha
      apply (hS a).mp
      intro s _
      change p (evaluateSection (a * abelianSectionBaseChange J s.val)) ∈ Z
      rw [projection_evaluateSection_mul_ground]
      exact ha s
    · intro ha s
      have hmem : evaluateSection (abelianSectionBaseChange (L := L) J s.val) ∈ ZL := by
        change p (evaluateSection (abelianSectionBaseChange (L := L) J s.val)) ∈ Z
        rw [evaluateSection_abelianSectionBaseChange]
        exact s.property
      have hv : evaluateSection (a * abelianSectionBaseChange (L := L) J s.val) ∈
          rationalTranslate (J.baseChange L) a ZL := by
        refine ⟨_, hmem, ?_⟩
        simp [← evaluateSection_comp]
      have hv' : rationalTranslate (J.baseChange L) a ZL = ZL := ha
      rw [hv'] at hv
      change p (evaluateSection (a * abelianSectionBaseChange J s.val)) ∈ Z at hv
      rw [projection_evaluateSection_mul_ground] at hv
      exact hv
  change C = CL
  rw [← closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hC,
    ← closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hCL]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, a, rfl⟩
    refine ⟨?_, a, rfl⟩
    exact (eval_mem_translationStabilizerLocus_iff _ _ hZL
      (closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hZL) a).mpr ((hPoint a).mp hx)
  · rintro ⟨hx, a, rfl⟩
    refine ⟨?_, a, rfl⟩
    exact (hPoint a).mpr ((eval_mem_translationStabilizerLocus_iff _ _ hZL
      (closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hZL) a).mp hx)

set_option backward.isDefEq.respectTransparency false in
private theorem range_subset_of_geometric_sections [IsAlgClosed L]
    (J : AbelianVariety k) {X : Over Bk} [LocallyOfFiniteType X.hom]
    (f : X ⟶ J.toOver) {C : Set J.toScheme} (hC : IsClosed C)
    (hPoints : ∀ t : TL ⟶ X, evaluateSection ((GE[J]).symm (t ≫ f)) ∈
      abelianBaseChangeProjection (L := L) J ⁻¹' C) : Set.range f.left ⊆ C := by
  let XL := (Over.pullback (g)).obj X
  let pr : XL.left ⟶ X.left := pullback.fst X.hom (g)
  have hFin : LocallyOfFiniteType XL.hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.snd X.hom (g)))
  have : JacobsonSpace XL.left := LocallyOfFiniteType.jacobsonSpace XL.hom
  let W : Set XL.left := (pr ≫ f.left) ⁻¹' C
  have hW : IsClosed W := hC.preimage (pr ≫ f.left).continuous
  have hclosed : closedPoints XL.left ⊆ W := by
    intro x hx
    let s : Ul ⟶ XL := Over.homMk (pointOfClosedPoint XL.hom x hx)
      (pointOfClosedPoint_comp _ _ _)
    let t : TL ⟶ X := ((Over.mapPullbackAdj (g)).homEquiv Ul X).symm s
    have h := hPoints t
    change abelianBaseChangeProjection (L := L) J (evaluateSection ((GE[J]).symm (t ≫ f))) ∈ C at h
    rw [projection_evaluateSection, MulEquiv.apply_symm_apply, Over.comp_left,
      Scheme.Hom.comp_apply] at h
    have ht : t.left = s.left ≫ pr := rfl
    rw [ht, Scheme.Hom.comp_apply] at h
    change f.left (pr (pointOfClosedPoint XL.hom x hx (IsLocalRing.closedPoint L))) ∈ C at h
    rwa [pointOfClosedPoint_apply] at h
  have hDense : closure (closedPoints XL.left) = Set.univ := by
    simpa only [Set.univ_inter, closure_univ] using
      (JacobsonSpace.closure_inter_closedPoints_eq_closure (X := XL.left)
        (S := Set.univ) isClosed_univ.isLocallyClosed)
  have hAll : Set.univ ⊆ W := hDense ▸ closure_minimal hclosed hW
  have : Surjective (g) := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (pullback.fst X.hom (g)).surjective x
  have hh : f.left (pr y) ∈ C := hAll (Set.mem_univ y)
  rwa [show pr y = x from hy] at hh

/-- The reduced ground-field incidence subscheme. -/
def groundTranslationIdeal (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z) :
    J.toScheme.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
      ⟨groundTranslationLocus J Z, isClosed_groundTranslationLocus J Z hZ⟩

/-- The reduced scheme underlying the descended stabilizer. -/
def groundTranslationScheme (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z) : Over Bk :=
  Over.mk ((groundTranslationIdeal J Z hZ).subschemeι ≫ J.toOver.hom)

/-- The natural closed embedding of the descended stabilizer. -/
def groundTranslationInclusion (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z) :
    groundTranslationScheme J Z hZ ⟶ J.toOver := Over.homMk (groundTranslationIdeal J Z hZ).subschemeι

instance (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z) :
    IsClosedImmersion (groundTranslationInclusion J Z hZ).left :=
  inferInstanceAs (IsClosedImmersion (groundTranslationIdeal J Z hZ).subschemeι)

instance (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z) :
    IsReduced (groundTranslationScheme J Z hZ).left := by
  change IsReduced (groundTranslationIdeal J Z hZ).subscheme
  unfold groundTranslationIdeal
  infer_instance

/-- The underlying image of the reduced stabilizer is the ground incidence locus. -/
theorem range_groundTranslationInclusion
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z) :
    Set.range (groundTranslationInclusion J Z hZ).left = groundTranslationLocus J Z := by
  change Set.range (groundTranslationIdeal J Z hZ).subschemeι = _
  rw [groundTranslationIdeal, Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The reduced incidence scheme is a closed subgroup over a perfect ground
field. Its points after base change are the geometric translation stabilizer. -/
theorem exists_grpObj_groundTranslationScheme [PerfectField k]
    (Kbar : Type u) [Field Kbar] [Algebra k Kbar] [IsAlgClosed Kbar]
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hDense : closure (Z ∩ rationalPointSet J.toOver) = Z) :
    ∃ _ : GrpObj (groundTranslationScheme J Z hZ),
      IsMonHom (groundTranslationInclusion J Z hZ) := by
  let V := 𝟙_ (Over (Spec (CommRingCat.of Kbar)))
  let T := Functor.obj (Over.map (Spec.algebraMap k Kbar)) V
  let E : (V ⟶ (J.baseChange Kbar).toOver) ≃* (T ⟶ J.toOver) :=
    GroupScheme.baseChangePointMulEquiv (Spec.algebraMap k Kbar) (Grp.mk J.toOver) V
  let G := J.toOver
  let C := groundTranslationScheme J Z hZ
  let j := groundTranslationInclusion J Z hZ
  let I := groundTranslationIdeal J Z hZ
  let p := abelianBaseChangeProjection (L := Kbar) J
  let ZL := p ⁻¹' Z
  let H := rationalTranslationStabilizer (J.baseChange Kbar) ZL
  have hClosed : IsClosed (groundTranslationLocus J Z) := isClosed_groundTranslationLocus J Z hZ
  have hZL : IsClosed ZL := hZ.preimage p.continuous
  have hRange : Set.range j.left = groundTranslationLocus J Z := range_groundTranslationInclusion J Z hZ
  have hGeom (a : V ⟶ (J.baseChange Kbar).toOver) :
      evaluateSection a ∈ p ⁻¹' groundTranslationLocus J Z ↔ a ∈ H := by
    rw [preimage_groundTranslationLocus_eq_geometric J Z hZ hDense]
    exact eval_mem_translationStabilizerLocus_iff _ _ hZL
      (closure_inter_rationalPointSet_eq_of_isAlgClosed _ _ hZL) a
  have hMem (t : T ⟶ C) : E.symm (t ≫ j) ∈ H := by
    apply (hGeom _).mp
    change p (evaluateSection (E.symm (t ≫ j))) ∈ groundTranslationLocus J Z
    rw [projection_evaluateSection]
    change (E (E.symm (t ≫ j))).left (IsLocalRing.closedPoint Kbar) ∈ groundTranslationLocus J Z
    rw [MulEquiv.apply_symm_apply, Over.comp_left, Scheme.Hom.comp_apply, ← hRange]
    exact ⟨t.left (IsLocalRing.closedPoint Kbar), rfl⟩
  have hCType : LocallyOfFiniteType C.hom := by
    change LocallyOfFiniteType (I.subschemeι ≫ J.toOver.hom)
    infer_instance
  have hCFin : LocallyOfFinitePresentation C.hom := inferInstance
  have hCRed : IsReduced C.left := inferInstanceAs (IsReduced (groundTranslationScheme J Z hZ).left)
  have hTensorRed : IsReduced (C ⊗ C).left := isReduced_pullback_of_perfectField C.hom C.hom
  have hUred : IsReduced (Uk).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hUtype : LocallyOfFiniteType (Uk).hom := by
    rw [Over.tensorUnit_hom]
    exact MorphismProperty.id_mem (W := @LocallyOfFiniteType) _
  have hTensorType : LocallyOfFiniteType (C ⊗ C).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  apply (GroupScheme.exists_grpObj_isMonHom_iff_ker_le j).mpr
  rw [show j.left.ker = I from Scheme.IdealSheafData.ker_subschemeι _]
  refine ⟨?_, ?_, ?_⟩ <;> apply Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
  · change Set.range (η[G]).left ⊆ groundTranslationLocus J Z
    apply range_subset_of_geometric_sections (L := Kbar) J η[G] hClosed
    intro t
    apply (hGeom _).mpr
    have h : t ≫ η[G] = (1 : T ⟶ G) := by rw [CategoryTheory.Hom.one_def, toUnit_unique t (toUnit T)]
    rw [h, map_one]
    exact H.one_mem
  · change Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ groundTranslationLocus J Z
    apply range_subset_of_geometric_sections (L := Kbar) J ((j ⊗ₘ j) ≫ μ[G]) hClosed
    intro t
    apply (hGeom _).mpr
    have ht : lift (t ≫ fst C C) (t ≫ snd C C) = t := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hm : t ≫ (j ⊗ₘ j) ≫ μ[G] = (t ≫ fst C C ≫ j) * (t ≫ snd C C ≫ j) := by
      calc
        _ = lift (t ≫ fst C C) (t ≫ snd C C) ≫ (j ⊗ₘ j) ≫ μ[G] := by rw [ht]
        _ = _ := by rw [← Category.assoc, lift_map, CategoryTheory.Hom.mul_def, Category.assoc, Category.assoc]
    rw [hm, map_mul]
    exact H.mul_mem (hMem (t ≫ fst C C)) (hMem (t ≫ snd C C))
  · change Set.range (j ≫ ι[G]).left ⊆ groundTranslationLocus J Z
    apply range_subset_of_geometric_sections (L := Kbar) J (j ≫ ι[G]) hClosed
    intro t
    apply (hGeom _).mpr
    rw [← Category.assoc, ← CategoryTheory.Hom.inv_def, map_inv]
    exact H.inv_mem (hMem t)

set_option backward.isDefEq.respectTransparency false in
/-- The descended stabilizer is smooth and proper, and its abelian identity
component remains the identity component after extending the ground field. -/
theorem exists_abelian_identityComponent_groundTranslationScheme [PerfectField k]
    (Kbar : Type u) [Field Kbar] [Algebra k Kbar] [IsAlgClosed Kbar]
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hDense : closure (Z ∩ rationalPointSet J.toOver) = Z) :
    let C := groundTranslationScheme J Z hZ
    let F := Over.pullback (Spec.algebraMap k Kbar)
    ∃ (H : GrpObj C) (A : AbelianVariety k) (i : A.toOver ⟶ C),
      IsMonHom (groundTranslationInclusion J Z hZ) ∧ IsMonHom i ∧
      Smooth C.hom ∧ IsProper C.hom ∧ IsClosedImmersion i.left ∧
      Set.range i.left = connectedComponent (evaluateSection H.one) ∧
      Set.range (F.map i).left =
        connectedComponent (evaluateSection (Functor.LaxMonoidal.ε F ≫ F.map H.one)) := by
  let C := groundTranslationScheme J Z hZ
  let I := groundTranslationIdeal J Z hZ
  let F := Over.pullback (Spec.algebraMap k Kbar)
  obtain ⟨H, hMon⟩ := exists_grpObj_groundTranslationScheme Kbar J Z hZ hDense
  let _ : GrpObj C := H
  have hProper : IsProper C.hom := by
    change IsProper (I.subschemeι ≫ J.toOver.hom)
    infer_instance
  have : IsReduced C.left := inferInstanceAs (IsReduced (groundTranslationScheme J Z hZ).left)
  have : GeometricallyReduced C.hom := geometricallyReduced_of_perfectField C.hom
  have : GrpObj (Over.mk C.hom) := H
  have hSmooth : Smooth C.hom := smooth_of_grpObj C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨A, i, hMonI, hClosedI, hi⟩ := exists_abelian_identity_component C
  refine ⟨H, A, i, hMon, hMonI, hSmooth, hProper, hClosedI, hi, ?_⟩
  let e := Functor.LaxMonoidal.ε F ≫ F.map H.one
  have hBase : Set.range (F.map i).left =
      pullback.fst C.hom (Spec.algebraMap k Kbar) ⁻¹' Set.range i.left :=
    Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left _ i)
  have hClopen : IsClopen (Set.range (F.map i).left) := by
    rw [hBase, hi]
    exact ⟨isClosed_connectedComponent.preimage (pullback.fst C.hom (Spec.algebraMap k Kbar)).continuous,
      isOpen_connectedComponent.preimage (pullback.fst C.hom (Spec.algebraMap k Kbar)).continuous⟩
  have hm : (Functor.LaxMonoidal.ε F ≫ F.map η[A.toOver]) ≫ F.map i = e := by
    rw [Category.assoc, ← F.map_comp, IsMonHom.one_hom]
  have hE : evaluateSection e ∈ Set.range (F.map i).left := by
    rw [← hm, evaluateSection_comp]
    exact Set.mem_range_self _
  have : IrreducibleSpace (F.obj A.toOver).left := inferInstanceAs
    (IrreducibleSpace (A.baseChange Kbar).toScheme)
  exact ((isPreconnected_range (F.map i).left.continuous).subset_connectedComponent hE).antisymm
    (hClopen.connectedComponent_subset hE)

end
end GonalityDensity

#print axioms GonalityDensity.preimage_groundTranslationLocus_eq_geometric

#print axioms GonalityDensity.exists_grpObj_groundTranslationScheme

#print axioms GonalityDensity.exists_abelian_identityComponent_groundTranslationScheme
