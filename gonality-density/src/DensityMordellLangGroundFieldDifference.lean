import DensityMordellLangDifferenceFiniteOpen
import DensityMordellLangGroundFieldTests
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# A finite arithmetic difference fibre

A rationally dense closed subvariety with finite geometric translation
stabilizer has a difference tuple defined over the ground field. Its
scheme-theoretic fibre is finite over that field.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {J : AbelianVariety k}

local notation "Bk" => Spec (CommRingCat.of k)
local notation "Bl" => Spec (CommRingCat.of L)
local notation "Uk" => 𝟙_ (Over Bk)
local notation "Ul" => 𝟙_ (Over Bl)
local notation "G" => J.toOver
local notation "Gpt" => (Uk ⟶ G)
local notation "TL" => Functor.obj (Over.map (Spec.algebraMap k L)) (Ul)
local notation "GE" => GroupScheme.baseChangePointMulEquiv (Spec.algebraMap k L) (Grp.mk J.toOver) (Ul)

set_option backward.isDefEq.respectTransparency false in
/-- Ground-field extension of a section agrees with the point-group pullback equivalence. -/
theorem abelianSectionBaseChange_eq_mulEquiv (s : Gpt) :
    abelianSectionBaseChange (L := L) J s = (GE).symm (toUnit (TL) ≫ s) := by
  apply (GE).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [GroupScheme.baseChangePointMulEquiv_apply_left]
  change pullback.lift (Spec.algebraMap k L ≫ s.left) (𝟙 _) _ ≫ pullback.fst _ _ =
    (toUnit (TL)).left ≫ s.left
  rw [pullback.lift_fst]
  have h : (toUnit (TL)).left = Spec.algebraMap k L := by
    let h₀ : Bl ⟶ Bk := (toUnit (TL)).left
    have w := (toUnit (TL)).w
    change h₀ ≫ 𝟙 Bk = 𝟙 Bl ≫ Spec.algebraMap k L at w
    simpa only [Category.comp_id, Category.id_comp] using w
  rw [h]

set_option backward.isDefEq.respectTransparency false in
private theorem isProper_overPullbackSection {X Y : Over Bk} (f : X ⟶ Y)
    [IsProper f.left] (s : Uk ⟶ Y) : IsProper (pullback f s).hom := by
  have hCart := (IsPullback.of_hasPullback f s).map (Over.forget Bk)
  have hProper : IsProper (pullback.snd f s).left :=
    MorphismProperty.of_isPullback (P := @IsProper) hCart (inferInstanceAs (IsProper f.left))
  let h : (pullback f s).left ⟶ Bk := (pullback.snd f s).left
  have hw := Over.w (pullback.snd f s)
  change h ≫ 𝟙 Bk = (pullback f s).hom at hw
  rw [Category.comp_id] at hw
  exact hw ▸ hProper

private theorem finite_underlying_of_finite_sections [IsAlgClosed k]
    (X : Over Bk) [LocallyOfFiniteType X.hom] [Finite (Uk ⟶ X)] : Finite X.left := by
  let e := pointEquivClosedPoint X.hom
  let s (z : closedPoints X.left) : Uk ⟶ X :=
    Over.homMk (e.symm z).val (e.symm z).property
  have hinj : Function.Injective s := by
    intro x y h
    apply e.symm.injective
    apply Subtype.ext
    exact congrArg Over.Hom.left h
  have : Finite (closedPoints X.left) := Finite.of_injective s hinj
  have hf : (closedPoints X.left).Finite := Set.toFinite _
  have hClosed : IsClosed (closedPoints X.left) := by
    have he : closedPoints X.left = ⋃ z ∈ closedPoints X.left, ({z} : Set X.left) := by
      ext x
      simp
    rw [he]
    exact hf.isClosed_biUnion fun _ hz ↦ hz
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hAll : closedPoints X.left = Set.univ := by
    rw [← hClosed.closure_eq]
    simpa only [Set.univ_inter, closure_univ] using
      (JacobsonSpace.closure_inter_closedPoints_eq_closure (X := X.left)
        (S := Set.univ) isClosed_univ.isLocallyClosed)
  exact Finite.of_finite_univ (hAll ▸ hf)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- If the arithmetic closed subvariety has dense rational points and finite
geometric translation stabilizer, finitely many ground-field points give an
actual difference fibre finite over the ground field. -/
theorem exists_finite_groundField_abelianDifferenceFibre [IsAlgClosed L]
    {X : Over Bk} (i : X ⟶ G) [IsClosedImmersion i.left]
    (hDense : closure (Set.range i.left ∩ rationalPointSet G) = Set.range i.left)
    (x : Uk ⟶ X)
    (hFinite : Finite (rationalTranslationStabilizer (J.baseChange L)
      (abelianBaseChangeProjection (L := L) J ⁻¹' Set.range i.left))) :
    ∃ S : Finset {z : Gpt // evaluateSection z ∈ Set.range i.left},
      let v : Uk ⟶ (∏ᶜ fun _ : ↥S ↦ G) :=
        Pi.lift fun z ↦ z.val.val / (x ≫ i)
      IsFinite (pullback (abelianDifferenceMorphism ↥S i) v).hom := by
  let Z := Set.range i.left
  let ZL := abelianBaseChangeProjection (L := L) J ⁻¹' Z
  let g := Spec.algebraMap k L
  let kappa : (Ul ⟶ (J.baseChange L).toOver) ≃* (TL ⟶ G) := GE
  let T := TL
  let m : T ⟶ Uk := toUnit T
  obtain ⟨S, hS⟩ := exists_finite_geometric_stabilizer_tests_ground_points (L := L)
    J Z i.left.isClosedEmbedding.isClosed_range hDense
  let b := x ≫ i
  let bL := abelianSectionBaseChange (L := L) J b
  let zL (j : ↥S) := abelianSectionBaseChange (L := L) J j.val.val
  let v : Uk ⟶ (∏ᶜ fun _ : ↥S ↦ G) := Pi.lift fun z ↦ z.val.val / b
  let d := abelianDifferenceMorphism ↥S i
  let F := pullback d v
  let p : F ⟶ X ⊗ (∏ᶜ fun _ : ↥S ↦ X) := pullback.fst d v
  let a (s : T ⟶ F) : Ul ⟶ (J.baseChange L).toOver := kappa.symm (s ≫ p ≫ fst _ _ ≫ i)
  let c (s : T ⟶ F) (j : ↥S) : Ul ⟶ (J.baseChange L).toOver := kappa.symm (s ≫ p ≫ snd _ _ ≫ Pi.π _ j ≫ i)
  have eval_mem (w : T ⟶ X) : evaluateSection (kappa.symm (w ≫ i)) ∈ ZL := by
    let u := kappa.symm (w ≫ i)
    have hval := GroupScheme.baseChangePointMulEquiv_apply_left g (Grp.mk J.toOver) (Ul) u
    change (kappa u).left = u.left ≫ pullback.fst J.toOver.hom g at hval
    rw [show kappa u = w ≫ i from MulEquiv.apply_symm_apply kappa _, Over.comp_left] at hval
    change pullback.fst J.toOver.hom g (evaluateSection u) ∈ Set.range i.left
    exact ⟨w.left (IsLocalRing.closedPoint L),
      congrArg (fun q : Bl ⟶ J.toScheme ↦ q (IsLocalRing.closedPoint L)) hval⟩
  have hproj (s : T ⟶ F) : (s ≫ p) ≫ d = m ≫ v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ v) (toUnit_unique _ _)
  have hdiff (s : T ⟶ F) (j : ↥S) : c s j / a s = zL j / bL := by
    have h := congrArg (fun q ↦ q ≫ Pi.π (fun _ : ↥S ↦ G) j) (hproj s)
    simp only [Category.assoc, v, Pi.lift_comp_π, GrpObj.comp_div,
      d, abelianDifferenceMorphism] at h
    have hc := congrArg kappa.symm h
    have hz : zL j = kappa.symm (m ≫ j.val.val) :=
      abelianSectionBaseChange_eq_mulEquiv (J := J) j.val.val
    have hb : bL = kappa.symm (m ≫ x ≫ i) :=
      abelianSectionBaseChange_eq_mulEquiv (J := J) b
    rw [hz, hb]
    simpa only [map_div, a, c] using hc
  have hcoord (s : T ⟶ F) (j : ↥S) : c s j = (a s / bL) * zL j := by
    calc
      c s j = (c s j / a s) * a s := (div_mul_cancel _ _).symm
      _ = (zL j / bL) * a s := by rw [hdiff]
      _ = (a s / bL) * zL j := by simp only [div_eq_mul_inv]; ac_rfl
  let H := rationalTranslationStabilizer (J.baseChange L) ZL
  let ψ (s : T ⟶ F) : H := ⟨a s / bL, (hS _).mp fun z hz ↦ by
    change evaluateSection ((a s / bL) * zL ⟨z, hz⟩) ∈ ZL
    rw [← hcoord s ⟨z, hz⟩]
    have hc := eval_mem (s ≫ p ≫ snd _ _ ≫ Pi.π _ ⟨z, hz⟩)
    rw [Category.assoc, Category.assoc, Category.assoc] at hc
    exact hc⟩
  have hψ : Function.Injective ψ := by
    intro s t he
    have he₀ : a s / bL = a t / bL := congrArg Subtype.val he
    have hea : a s = a t := by
      have h := congrArg (· * bL) he₀
      simpa only [div_mul_cancel] using h
    have hec (j : ↥S) : c s j = c t j := by rw [hcoord s j, hcoord t j, he₀]
    have hi : Mono i := Over.mono_of_mono_left i
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · apply (cancel_mono i).mp
        exact kappa.symm.injective hea
      · apply Pi.hom_ext
        intro j
        apply (cancel_mono i).mp
        exact kappa.symm.injective (hec j)
    · exact toUnit_unique (s ≫ pullback.snd d v) (t ≫ pullback.snd d v)
  have : Finite H := hFinite
  have : Finite (T ⟶ F) := Finite.of_injective ψ hψ
  let FL := (Over.pullback g).obj F
  let E := (Over.mapPullbackAdj g).homEquiv (Ul) F
  have : Finite (Ul ⟶ FL) := Finite.of_injective E.symm E.symm.injective
  have hProperD : IsProper d.left := isProper_abelianDifferenceMorphism i ↥S
  have hProperF : IsProper F.hom := isProper_overPullbackSection d v
  have hProperFL : IsProper FL.hom := inferInstanceAs
    (IsProper (pullback.snd F.hom g))
  have : Finite ↥(pullback F.hom g) := finite_underlying_of_finite_sections FL
  have : Surjective g := ⟨fun u ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have : Finite F.left := Finite.of_surjective (pullback.fst F.hom g) (pullback.fst F.hom g).surjective
  have : LocallyQuasiFinite F.hom :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ ↦ Set.toFinite _
  exact ⟨S, IsFinite.of_isProper_of_locallyQuasiFinite F.hom⟩

/-- On a geometrically irreducible subvariety of an abelian variety with dense
rational points and finite geometric stabilizer, a difference map is finite
and surjective over a dense open of its image, all over the ground field. -/
theorem exists_finite_dense_open_groundField_abelianDifference [IsAlgClosed L]
    {X : Over Bk} [GeometricallyIrreducible X.hom]
    (i : X ⟶ G) [IsClosedImmersion i.left]
    (hDense : closure (Set.range i.left ∩ rationalPointSet G) = Set.range i.left)
    (hFinite : Finite (rationalTranslationStabilizer (J.baseChange L)
      (abelianBaseChangeProjection (L := L) J ⁻¹' Set.range i.left))) :
    ∃ S : Finset {z : Gpt // evaluateSection z ∈ Set.range i.left},
      let d := (abelianDifferenceMorphism ↥S i).left
      ∃ V : d.image.Opens, Dense (V : Set d.image) ∧
        Dense (d.toImage ⁻¹' (V : Set d.image)) ∧
        IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  have : IrreducibleSpace X.left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton X.hom
  have hNonempty : (Set.range i.left ∩ rationalPointSet G).Nonempty := by
    by_contra! h
    rw [h, closure_empty] at hDense
    exact (Set.range_nonempty i.left).ne_empty hDense.symm
  obtain ⟨_, hy, s, rfl⟩ := hNonempty
  obtain ⟨x, _⟩ := exists_section_factoring_closedImmersion i s hy
  obtain ⟨S, hS⟩ := exists_finite_groundField_abelianDifferenceFibre i hDense x hFinite
  obtain ⟨_, _, V, hyV, hV, hSurj⟩ := finite_open_abelianDifference_of_isFinite_fibre i x S hS
  obtain ⟨hDenseV, hDensePreimage⟩ := dense_abelianDifference_open_of_mem i ↥S V hyV
  exact ⟨S, V, hDenseV, hDensePreimage, hV, hSurj⟩

set_option backward.isDefEq.respectTransparency false in
/-- The image of a closed subvariety under an abelian homomorphism is saturated
on rational sections once its geometric translation stabilizer contains the
geometric kernel. Passing through a geometric point of a scheme-theoretic
fibre avoids requiring any lifting on ground-field rational points. -/
theorem rational_image_saturation_of_geometric_kernel_le [IsAlgClosed L]
    {X : Over Bk} {A : AbelianVariety k} (i : X ⟶ G) [IsClosedImmersion i.left]
    (q : G ⟶ A.toOver) [IsMonHom q]
    (hKernel : ∀ t : Ul ⟶ (J.baseChange L).toOver,
      (GE) t ≫ q = 1 → t ∈ rationalTranslationStabilizer (J.baseChange L)
        (abelianBaseChangeProjection (L := L) J ⁻¹' Set.range i.left))
    (s : Gpt) (hs : q.left (evaluateSection s) ∈ q.left '' Set.range i.left) :
    evaluateSection s ∈ Set.range i.left := by
  let d := i ≫ q
  let w := s ≫ q
  let F := pullback d w
  let P : F ⟶ X := pullback.fst d w
  let g := Spec.algebraMap k L
  let FL := (Over.pullback g).obj F
  let kappa : (Ul ⟶ (J.baseChange L).toOver) ≃* (TL ⟶ G) := GE
  let ZL := abelianBaseChangeProjection (L := L) J ⁻¹' Set.range i.left
  have hRange : Set.range P.left = d.left ⁻¹' Set.range w.left :=
    Scheme.Pullback.range_fst_of_isPullback ((IsPullback.of_hasPullback d w).map (Over.forget Bk))
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hs
  have hx' : x ∈ Set.range P.left := by
    rw [hRange]
    refine ⟨IsLocalRing.closedPoint k, ?_⟩
    simpa only [d, w, Over.comp_left, Scheme.Hom.comp_apply, evaluateSection] using hx.symm
  obtain ⟨y, -⟩ := hx'
  have hg : Surjective g := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have : Nonempty FL.left :=
    ((pullback.fst F.hom g).surjective y).nonempty
  have hProperX : IsProper X.hom := by rw [← Over.w i]; infer_instance
  have hProperD : IsProper d.left := by
    have hh : IsProper (d.left ≫ A.toOver.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp d.left A.toOver.hom
  have hProperF : IsProper F.hom := isProper_overPullbackSection d w
  have hProperFL : IsProper FL.hom := inferInstanceAs (IsProper (pullback.snd F.hom g))
  have : JacobsonSpace FL.left := LocallyOfFiniteType.jacobsonSpace FL.hom
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (X := FL.left) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  let u : Ul ⟶ FL := Over.homMk (pointOfClosedPoint FL.hom z hz)
    (pointOfClosedPoint_comp FL.hom z hz)
  let t : TL ⟶ F := ((Over.mapPullbackAdj g).homEquiv (Ul) F).symm u
  let v := t ≫ P
  let a := kappa.symm (v ≫ i)
  let sL := abelianSectionBaseChange (L := L) J s
  let kernelElt := sL / a
  have hm : kappa sL = toUnit (TL) ≫ s := by
    rw [show sL = kappa.symm (toUnit (TL) ≫ s) from
      abelianSectionBaseChange_eq_mulEquiv (J := J) s, MulEquiv.apply_symm_apply]
  have hd : (kappa a) ≫ q = (kappa sL) ≫ q := by
    rw [show kappa a = v ≫ i from MulEquiv.apply_symm_apply kappa _, hm,
      Category.assoc, Category.assoc]
    change (t ≫ P) ≫ d = toUnit (TL) ≫ w
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    rw [toUnit_unique (t ≫ pullback.snd d w) (toUnit (TL))]
  have hker : kernelElt ∈ rationalTranslationStabilizer (J.baseChange L) ZL := by
    apply hKernel
    let f : (TL ⟶ G) →* (TL ⟶ A.toOver) := IsMonHom.monoidHom q TL
    change f (kappa (sL / a)) = 1
    rw [map_div, map_div]
    exact div_eq_one.mpr hd.symm
  have ha : evaluateSection a ∈ ZL := by
    have h := GroupScheme.baseChangePointMulEquiv_apply_left g (Grp.mk J.toOver) (Ul) a
    change (kappa a).left = a.left ≫ pullback.fst J.toOver.hom g at h
    rw [show kappa a = v ≫ i from MulEquiv.apply_symm_apply kappa _, Over.comp_left] at h
    change pullback.fst J.toOver.hom g (evaluateSection a) ∈ Set.range i.left
    exact ⟨v.left (IsLocalRing.closedPoint L),
      congrArg (fun j : Bl ⟶ J.toScheme ↦ j (IsLocalRing.closedPoint L)) h⟩
  have ha' : rationalTranslate (J.baseChange L) kernelElt ZL = ZL := hker
  have hImage : evaluateSection sL ∈ rationalTranslate (J.baseChange L) kernelElt ZL := by
    refine ⟨evaluateSection a, ha, ?_⟩
    rw [← evaluateSection_comp, comp_leftTranslation_hom]
    have hunit : toUnit (Ul) = 𝟙 (Ul) := toUnit_unique _ _
    rw [hunit, Category.id_comp]
    exact congrArg evaluateSection (div_mul_cancel sL a)
  rw [ha'] at hImage
  change abelianBaseChangeProjection (L := L) J (evaluateSection sL) ∈ Set.range i.left at hImage
  rwa [evaluateSection_abelianSectionBaseChange] at hImage

/-- Rational-point saturation for an arbitrary closed subset and an abelian
homomorphism whose geometric kernel stabilizes that subset. -/
theorem rational_closedImage_saturation_of_geometric_kernel_le [IsAlgClosed L]
    {A : AbelianVariety k} (q : G ⟶ A.toOver) [IsMonHom q]
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hKernel : ∀ t : Ul ⟶ (J.baseChange L).toOver,
      (GE) t ≫ q = 1 → t ∈ rationalTranslationStabilizer (J.baseChange L)
        (abelianBaseChangeProjection (L := L) J ⁻¹' Z))
    (s : Gpt) (hs : q.left (evaluateSection s) ∈ q.left '' Z) : evaluateSection s ∈ Z := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩
  let X : Over Bk := Over.mk (I.subschemeι ≫ J.toOver.hom)
  let i : X ⟶ G := Over.homMk I.subschemeι rfl
  have hi : Set.range i.left = Z := by
    change Set.range I.subschemeι = Z
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hKernel' : ∀ t : Ul ⟶ (J.baseChange L).toOver,
      (GE) t ≫ q = 1 → t ∈ rationalTranslationStabilizer (J.baseChange L)
        (abelianBaseChangeProjection (L := L) J ⁻¹' Set.range i.left) := by
    simpa only [hi] using hKernel
  have hm := rational_image_saturation_of_geometric_kernel_le i q hKernel' s (by simpa only [hi] using hs)
  simpa only [hi] using hm

end
end GonalityDensity

#print axioms GonalityDensity.exists_finite_groundField_abelianDifferenceFibre

#print axioms GonalityDensity.exists_finite_dense_open_groundField_abelianDifference

#print axioms GonalityDensity.rational_image_saturation_of_geometric_kernel_le

#print axioms GonalityDensity.rational_closedImage_saturation_of_geometric_kernel_le
