import DensityMordellLangSubgroup
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.GroupTheory.Finiteness

/-!
# Descent of Mordell–Lang coset covers

The finitely generated subgroup formulation over an algebraically closed
extension supplies the rational cover used in the gonality argument. The
geometric-closure formulation also supplies the rational cover directly.
The descent works on sections and allows geometric cosets with origins
defined only over the extension field.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

section Group

variable {G H : Type*} [Group G] [Group H]

private def leftCoset (a : G) (H₀ : Subgroup G) : Set G :=
  (fun x ↦ a * x) '' (H₀ : Set G)

private lemma preimage_leftCoset_eq (f : G →* H) (a : H) (H₀ : Subgroup H)
    (g : G) (hg : f g ∈ leftCoset a H₀) :
    f ⁻¹' leftCoset a H₀ = leftCoset g (H₀.comap f) := by
  obtain ⟨h, hh, he⟩ := hg
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨g⁻¹ * x, ?_, by group⟩
    change f (g⁻¹ * x) ∈ H₀
    rw [map_mul, map_inv, ← he, ← hyx]
    change (a * h)⁻¹ * (a * y) ∈ H₀
    rw [show (a * h)⁻¹ * (a * y) = h⁻¹ * y by group]
    exact H₀.mul_mem (H₀.inv_mem hh) hy
  · rintro ⟨y, hy, rfl⟩
    change f y ∈ H₀ at hy
    exact ⟨h * f y, H₀.mul_mem hh hy, by rw [map_mul, ← he, _root_.mul_assoc]⟩

/-- Pulling back a finite cover by cosets along a homomorphism again gives a
finite cover by cosets. A target coset contributes precisely when it has a lift. -/
theorem exists_finite_coset_cover_preimage (f : G →* H) (Z : Set H) {n : ℕ}
    (a : Fin n → H) (h : Fin n → Subgroup H)
    (hCover : Z = ⋃ i, leftCoset (a i) (h i)) :
    ∃ (m : ℕ) (b : Fin m → G) (h' : Fin m → Subgroup G),
      f ⁻¹' Z = ⋃ i, leftCoset (b i) (h' i) := by
  classical
  let I := {i : Fin n // (f ⁻¹' leftCoset (a i) (h i)).Nonempty}
  let b (i : I) : G := i.property.choose
  have hb (i : I) : f (b i) ∈ leftCoset (a i) (h i) := i.property.choose_spec
  let e := Fintype.equivFin I
  refine ⟨_, fun i ↦ b (e.symm i), fun i ↦ (h (e.symm i)).comap f, ?_⟩
  ext x
  simp only [hCover, Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    let j : I := ⟨i, x, hi⟩
    refine ⟨e j, ?_⟩
    rw [e.symm_apply_apply, ← preimage_leftCoset_eq f _ _ (b j) (hb j)]
    exact hi
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, Set.mem_preimage.mp ((preimage_leftCoset_eq f _ _ _
      (hb (e.symm i))).symm ▸ hi)⟩

end Group

private abbrev fieldBase (k : Type u) [Field k] := Spec (CommRingCat.of k)

private abbrev rationalUnit (k : Type u) [Field k] := 𝟙_ (Over (fieldBase k))

/-- The abstract coset-cover formulation on the intersection of a closed
subset with any finitely generated subgroup of the rational section group. -/
def MordellLangFinitelyGenerated {k : Type u} [Field k] (J : Grp (Over (fieldBase k))) : Prop :=
  ∀ (Γ : Subgroup (rationalUnit k ⟶ J.X)) [Group.FG Γ] (Z : Set J.X.left), IsClosed Z →
    ∃ (n : ℕ) (a : Fin n → Γ) (h : Fin n → Subgroup Γ),
      {s : Γ | evaluateSection (s : rationalUnit k ⟶ J.X) ∈ Z} =
        ⋃ i, leftCoset (a i) (h i)

section FieldExtension

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

private abbrev fieldMap := Spec.map (CommRingCat.ofHom (algebraMap k L))

private abbrev extensionGroup (J : Grp (Over (fieldBase k))) :=
  (Over.pullback (fieldMap (k := k) (L := L))).mapGrp.obj J

private def rationalSectionExtension (J : Grp (Over (fieldBase k))) :
    (rationalUnit k ⟶ J.X) →* (rationalUnit L ⟶ (extensionGroup (L := L) J).X) :=
  let t := fieldMap (k := k) (L := L)
  let m := toUnit ((Over.map t).obj (rationalUnit L))
  (GroupScheme.baseChangePointMulEquiv t J (rationalUnit L)).symm.toMonoidHom.comp
    { toFun := fun x ↦ m ≫ x
      map_one' := MonObj.comp_one _
      map_mul' := fun x y ↦ MonObj.comp_mul m x y }

set_option backward.isDefEq.respectTransparency false in
private theorem evaluateSection_extension_fst (J : Grp (Over (fieldBase k)))
    (x : rationalUnit k ⟶ J.X) :
    pullback.fst J.X.hom (fieldMap (k := k) (L := L))
      (evaluateSection (rationalSectionExtension (L := L) J x)) = evaluateSection x := by
  let t := fieldMap (k := k) (L := L)
  let m := toUnit ((Over.map t).obj (rationalUnit L))
  have hm := GroupScheme.baseChangePointMulEquiv_apply_left t J (rationalUnit L)
    (rationalSectionExtension (L := L) J x)
  have h := congrArg (fun f : (fieldBase L) ⟶ J.X.left ↦ f (IsLocalRing.closedPoint L)) hm
  rw [Scheme.Hom.comp_apply] at h
  have hφ : rationalSectionExtension (L := L) J x =
      (GroupScheme.baseChangePointMulEquiv t J (rationalUnit L)).symm (m ≫ x) := rfl
  rw [hφ, MulEquiv.apply_symm_apply] at h
  change (m ≫ x).left (IsLocalRing.closedPoint L) = _ at h
  have : Subsingleton (↥(rationalUnit k).left) := by
    rw [Over.tensorUnit_left]
    infer_instance
  rw [Over.comp_left, Scheme.Hom.comp_apply,
    show m.left (IsLocalRing.closedPoint L) = IsLocalRing.closedPoint k from Subsingleton.elim _ _] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- A finitely generated subgroup form of Mordell–Lang on the actual abelian
variety after a field extension, together with finite generation over the base,
implies the arithmetic rational-point coset cover used in Lemma 4.1. -/
theorem mordellLangPointCosetCover_of_finitelyGenerated_after_extension
    (J : AbelianVariety k) [Group.FG (rationalUnit k ⟶ J.toOver)]
    (hML : MordellLangFinitelyGenerated (extensionGroup (L := L) (Grp.mk J.toOver))) :
    MordellLangPointCosetCover J := by
  let G := Grp.mk J.toOver
  let φ := rationalSectionExtension (L := L) G
  let Γ := φ.range
  have : Group.FG Γ := Group.fg_of_surjective (f := φ.rangeRestrict) φ.rangeRestrict_surjective
  intro Z hZ
  let π := pullback.fst J.toOver.hom (fieldMap (k := k) (L := L))
  let Z' := π ⁻¹' Z
  obtain ⟨n, a, h, hCover⟩ := hML Γ Z' (hZ.preimage π.continuous)
  obtain ⟨m, b, h', hb⟩ := exists_finite_coset_cover_preimage φ.rangeRestrict _ a h hCover
  have hpre : (φ.rangeRestrict ⁻¹'
      {s : Γ | evaluateSection (s : rationalUnit L ⟶ (extensionGroup (L := L) G).X) ∈ Z'}) =
        {s : (rationalUnit k ⟶ J.toOver) | evaluateSection s ∈ Z} := by
    ext s
    change π (evaluateSection (φ s)) ∈ Z ↔ evaluateSection s ∈ Z
    rw [evaluateSection_extension_fst G s]
  have hb' : {s : (rationalUnit k ⟶ J.toOver) | evaluateSection s ∈ Z} =
      ⋃ i, leftCoset (b i) (h' i) := hpre.symm.trans hb
  refine ⟨m, b, h', ?_, ?_⟩
  · intro j x ⟨s, hs, hxs⟩
    rw [← hxs]
    have hx : b j * s ∈ ⋃ j, leftCoset (b j) (h' j) :=
      Set.mem_iUnion.mpr ⟨j, ⟨s, hs, rfl⟩⟩
    rw [← hb'] at hx
    exact hx
  · rintro _ ⟨hz, s, rfl⟩
    change evaluateSection s ∈ ⋃ j, _
    have hx : s ∈ {s : (rationalUnit k ⟶ J.toOver) | evaluateSection s ∈ Z} := hz
    rw [hb'] at hx
    obtain ⟨j, z, hz', he⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j, z, hz', congrArg evaluateSection he⟩

/-- The finitely generated subgroup statement over an algebraic closure yields
the geometric cosets over the number field of definition. -/
theorem mordellLangRationalCosetCover_of_finitelyGenerated_after_algClosure
    [CharZero k] (J : AbelianVariety k) [Group.FG (rationalUnit k ⟶ J.toOver)]
    (hML : MordellLangFinitelyGenerated
      (extensionGroup (L := AlgebraicClosure k) (Grp.mk J.toOver))) :
    MordellLangRationalCosetCover J :=
  mordellLangRationalCosetCover_of_point_coset_cover J
    (mordellLangPointCosetCover_of_finitelyGenerated_after_extension J hML)

end FieldExtension

section GeometricCosets

variable {k : Type u} [Field k]

private abbrev cosetPointHom {J : AbelianVariety k} (c : RationalAbelianCoset J) :
    (rationalUnit k ⟶ c.A.toOver) →* (rationalUnit k ⟶ J.toOver) :=
  IsMonHom.monoidHom c.inclusion (rationalUnit k)

set_option backward.isDefEq.respectTransparency false in
/-- A rational point lies on a closed abelian coset exactly when its section is
in the translate of the subgroup of sections of the abelian subvariety. -/
theorem evaluateSection_mem_range_abelianCoset_iff {J : AbelianVariety k}
    (c : RationalAbelianCoset J) (s : rationalUnit k ⟶ J.toOver) :
    evaluateSection s ∈ Set.range c.embedding.left ↔
      ∃ t : rationalUnit k ⟶ c.A.toOver, s = c.origin * (t ≫ c.inclusion) := by
  have translate (t : rationalUnit k ⟶ c.A.toOver) :
      t ≫ c.embedding = c.origin * (t ≫ c.inclusion) := by
    rw [RationalAbelianCoset.embedding, ← Category.assoc, comp_leftTranslation_hom]
    simp
  have : Subsingleton (rationalUnit k).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have : IsReduced (rationalUnit k).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  constructor
  · intro hs
    have hrange : Set.range s.left ⊆ Set.range c.embedding.left := by
      rintro _ ⟨x, rfl⟩
      have h : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      simpa only [h, evaluateSection] using hs
    obtain ⟨a, ha, -⟩ := existsUnique_lift_closedImmersion_of_range_subset
      s.left c.embedding.left hrange
    let t : rationalUnit k ⟶ c.A.toOver := Over.homMk a (by
      rw [← Over.w c.embedding, ← Category.assoc, ha, Over.w s])
    have h : t ≫ c.embedding = s := Over.OverMorphism.ext ha
    exact ⟨t, h.symm.trans (translate t)⟩
  · rintro ⟨t, rfl⟩
    rw [← translate, evaluateSection_comp]
    exact Set.mem_range_self _

private theorem evaluateSection_preimage_range_abelianCoset {J : AbelianVariety k}
    (c : RationalAbelianCoset J) :
    evaluateSection ⁻¹' Set.range c.embedding.left = leftCoset c.origin (cosetPointHom c).range := by
  ext s
  rw [Set.mem_preimage, evaluateSection_mem_range_abelianCoset_iff]
  change (∃ t : rationalUnit k ⟶ c.A.toOver, s = c.origin * (t ≫ c.inclusion)) ↔
    ∃ y, (∃ t : rationalUnit k ⟶ c.A.toOver, t ≫ c.inclusion = y) ∧ c.origin * y = s
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t ≫ c.inclusion, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    exact ⟨t, ht.symm⟩

variable {L : Type u} [Field L] [Algebra k L]

/-- Projection from the field base change of an abelian variety. -/
abbrev abelianBaseChangeProjection (J : AbelianVariety k) : (J.baseChange L).toScheme ⟶ J.toScheme :=
  pullback.fst J.toOver.hom (fieldMap (k := k) (L := L))

private abbrev baseChangedSection (J : AbelianVariety k) :
    (rationalUnit k ⟶ J.toOver) →* (rationalUnit L ⟶ (J.baseChange L).toOver) :=
  rationalSectionExtension (L := L) (Grp.mk J.toOver)

private theorem evaluateSection_baseChanged (J : AbelianVariety k)
    (s : rationalUnit k ⟶ J.toOver) :
    abelianBaseChangeProjection (L := L) J (evaluateSection (baseChangedSection (L := L) J s)) =
      evaluateSection s :=
  evaluateSection_extension_fst (L := L) (Grp.mk J.toOver) s

/-- The extended rational sections on a closed subset of the original abelian
variety, viewed as geometric points of the base-changed variety. -/
def extendedRationalPointSet (J : AbelianVariety k) (Z : Set J.toScheme) :
    Set (J.baseChange L).toScheme :=
  (fun s : rationalUnit k ⟶ J.toOver ↦ evaluateSection (baseChangedSection (L := L) J s)) ''
    {s | evaluateSection s ∈ Z}

set_option backward.isDefEq.respectTransparency false in
/-- The entire fibre over a rational point of the base field is its unique
extended rational point. Thus the extended set is an actual inverse image. -/
theorem extendedRationalPointSet_eq_preimage (J : AbelianVariety k) (Z : Set J.toScheme) :
    extendedRationalPointSet (L := L) J Z =
      abelianBaseChangeProjection (L := L) J ⁻¹' (Z ∩ rationalPointSet J.toOver) := by
  let F := Over.pullback (fieldMap (k := k) (L := L))
  let π := abelianBaseChangeProjection (L := L) J
  let ε := Functor.LaxMonoidal.ε F
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    change π (evaluateSection (baseChangedSection (L := L) J s)) ∈
      Z ∩ rationalPointSet J.toOver
    rw [evaluateSection_baseChanged]
    exact ⟨hs, ⟨s, rfl⟩⟩
  · rintro ⟨hyZ, s, hs⟩
    let y₀ := evaluateSection (baseChangedSection (L := L) J s)
    have hy₀ : π y₀ = evaluateSection s := evaluateSection_baseChanged J s
    have hRange : Set.range (F.map s).left = π ⁻¹' Set.range s.left :=
      Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left _ s)
    have h₀ : y₀ ∈ Set.range (F.map s).left := by
      rw [hRange]
      exact ⟨IsLocalRing.closedPoint k, hy₀.symm⟩
    have h₁ : y ∈ Set.range (F.map s).left := by
      rw [hRange]
      exact ⟨IsLocalRing.closedPoint k, hs⟩
    have : IsIso ε := inferInstance
    have : Subsingleton (rationalUnit L).left := by
      rw [Over.tensorUnit_left]
      infer_instance
    let e : (rationalUnit L).left ≅ (F.obj (rationalUnit k)).left :=
      (Over.forget (fieldBase L)).mapIso (asIso ε)
    have : Subsingleton (F.obj (rationalUnit k)).left := e.inv.homeomorph.subsingleton
    obtain ⟨x₀, hx₀⟩ := h₀
    obtain ⟨x, hx⟩ := h₁
    have he : y₀ = y := by rw [← hx₀, ← hx, Subsingleton.elim x₀ x]
    refine ⟨s, ?_, he⟩
    change evaluateSection s ∈ Z
    change evaluateSection s = π y at hs
    rw [hs]
    exact hyZ

/-- Zariski closure of a set of rational points commutes with extension of
the base field. The projection is universally open for every field extension. -/
theorem closure_extendedRationalPointSet (J : AbelianVariety k) (Z : Set J.toScheme) :
    closure (extendedRationalPointSet (L := L) J Z) =
      abelianBaseChangeProjection (L := L) J ⁻¹' closure (Z ∩ rationalPointSet J.toOver) := by
  let π := abelianBaseChangeProjection (L := L) J
  have : UniversallyOpen π := inferInstanceAs
    (UniversallyOpen (pullback.fst J.toOver.hom (fieldMap (k := k) (L := L))))
  rw [extendedRationalPointSet_eq_preimage,
    π.isOpenMap.preimage_closure_eq_closure_preimage π.continuous]

/-- The geometric-closure form of arithmetic Mordell–Lang for the base rational
points. It requires a finite union of geometric cosets for the closure of the
extended rational sections, with no separate finite-generation premise. -/
def MordellLangGeometricClosure (J : AbelianVariety k) : Prop :=
  ∀ Z : Set J.toScheme, IsClosed Z →
    ∃ (n : ℕ) (c : Fin n → RationalAbelianCoset (J.baseChange L)),
      closure (extendedRationalPointSet (L := L) J Z) = ⋃ i, Set.range (c i).embedding.left

set_option backward.isDefEq.respectTransparency false in
/-- A geometric closure written as finitely many actual abelian cosets yields
the rational-point coset cover required by Lemma 4.1. The cosets over the
extension may have non-rational origins. -/
theorem mordellLangPointCosetCover_of_geometricClosure (J : AbelianVariety k)
    (hML : MordellLangGeometricClosure (L := L) J) :
    MordellLangPointCosetCover J := by
  intro Z hZ
  let φ := baseChangedSection (L := L) J
  let π := abelianBaseChangeProjection (L := L) J
  let R := {s : rationalUnit k ⟶ J.toOver | evaluateSection s ∈ Z}
  let R' := closure (extendedRationalPointSet (L := L) J Z)
  let T := evaluateSection ⁻¹' R'
  obtain ⟨n, c, hc⟩ := hML Z hZ
  have hT : T = ⋃ i, leftCoset (c i).origin (cosetPointHom (c i)).range := by
    change evaluateSection ⁻¹' R' = _
    change R' = _ at hc
    rw [hc, Set.preimage_iUnion]
    simp_rw [evaluateSection_preimage_range_abelianCoset]
  have hR : φ ⁻¹' T = R := by
    ext s
    change evaluateSection (φ s) ∈ R' ↔ evaluateSection s ∈ Z
    constructor
    · intro hs
      have hclosure : R' ⊆ π ⁻¹' Z := by
        dsimp only [R']
        rw [closure_extendedRationalPointSet]
        exact Set.preimage_mono (closure_minimal Set.inter_subset_left hZ)
      have hh := hclosure hs
      change abelianBaseChangeProjection (L := L) J (evaluateSection (baseChangedSection (L := L) J s)) ∈ Z at hh
      rw [evaluateSection_baseChanged] at hh
      exact hh
    · intro hs
      exact subset_closure ⟨s, hs, rfl⟩
  obtain ⟨m, b, h, hb⟩ := exists_finite_coset_cover_preimage φ T
    (fun i ↦ (c i).origin) (fun i ↦ (cosetPointHom (c i)).range) hT
  have hCover : R = ⋃ i, leftCoset (b i) (h i) := hR.symm.trans hb
  refine ⟨m, b, h, ?_, ?_⟩
  · rintro j _ ⟨s, hs, rfl⟩
    have hmem : b j * s ∈ ⋃ i, leftCoset (b i) (h i) :=
      Set.mem_iUnion.mpr ⟨j, s, hs, rfl⟩
    change b j * s ∈ R
    rw [hCover]
    exact hmem
  · rintro _ ⟨hz, s, rfl⟩
    have hs : s ∈ R := hz
    rw [hCover] at hs
    obtain ⟨i, t, ht, he⟩ := Set.mem_iUnion.mp hs
    exact Set.mem_iUnion.mpr ⟨i, t, ht, congrArg evaluateSection he⟩

/-- The geometric-closure formulation gives actual rational abelian translates
in the original variety, rather than abstract subgroups of sections. -/
theorem mordellLangRationalCosetCover_of_geometricClosure [PerfectField k] (J : AbelianVariety k)
    (hML : MordellLangGeometricClosure (L := L) J) :
    MordellLangRationalCosetCover J :=
  mordellLangRationalCosetCover_of_point_coset_cover J
    (mordellLangPointCosetCover_of_geometricClosure J hML)

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a rational coset as a closed immersion of the translated
abelian subvariety into the geometric abelian variety. -/
def RationalAbelianCoset.baseChange {J : AbelianVariety k} (c : RationalAbelianCoset J) :
    RationalAbelianCoset (J.baseChange L) where
  A := c.A.baseChange L
  inclusion := (Over.pullback (fieldMap (k := k) (L := L))).map c.inclusion
  isMonHom := by
    change IsMonHom ((Over.pullback (fieldMap (k := k) (L := L))).map c.inclusion)
    infer_instance
  isClosedImmersion := MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left _ c.inclusion).flip inferInstance
  origin := Functor.LaxMonoidal.ε (Over.pullback (fieldMap (k := k) (L := L))) ≫
    (Over.pullback (fieldMap (k := k) (L := L))).map c.origin

set_option backward.isDefEq.respectTransparency false in
private theorem RationalAbelianCoset.embedding_baseChange {J : AbelianVariety k}
    (c : RationalAbelianCoset J) :
    (c.baseChange (L := L)).embedding =
      (Over.pullback (fieldMap (k := k) (L := L))).map c.embedding := by
  let F := Over.pullback (fieldMap (k := k) (L := L))
  let ε := Functor.LaxMonoidal.ε F
  change F.map c.inclusion ≫
    (leftTranslation (ε ≫ F.map c.origin)).hom =
      F.map (c.inclusion ≫ (leftTranslation c.origin).hom)
  rw [F.map_comp]
  congr 1
  rw [leftTranslation_hom, leftTranslation_hom, F.map_mul, F.map_id,
    F.map_comp, ← Category.assoc]
  congr 2
  have : IsIso ε := inferInstance
  apply (cancel_mono (inv ε)).mp
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact (toUnit_unique _ _).symm

/-- The range of a base-changed coset is the inverse image of its range. -/
theorem RationalAbelianCoset.range_baseChange {J : AbelianVariety k}
    (c : RationalAbelianCoset J) :
    Set.range (c.baseChange (L := L)).embedding.left =
      abelianBaseChangeProjection (L := L) J ⁻¹' Set.range c.embedding.left := by
  rw [RationalAbelianCoset.embedding_baseChange]
  exact Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left _ c.embedding)

/-- The arithmetic and geometric-closure forms give equivalent statements over
a perfect base field, with geometric cosets after any field extension. -/
theorem mordellLangRationalCosetCover_iff_geometricClosure [PerfectField k]
    (J : AbelianVariety k) :
    MordellLangRationalCosetCover J ↔ MordellLangGeometricClosure (L := L) J := by
  refine ⟨fun hML Z _ ↦ ?_, mordellLangRationalCosetCover_of_geometricClosure J⟩
  let T := closure (Z ∩ rationalPointSet J.toOver)
  obtain ⟨n, c, hc, hCover⟩ := hML T isClosed_closure
  have h : T = ⋃ i, Set.range (c i).embedding.left := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ (isClosed_iUnion_of_finite fun i ↦
        (c i).embedding.left.isClosedEmbedding.isClosed_range)
      intro x hx
      exact hCover ⟨subset_closure hx, hx.2⟩
    · exact Set.iUnion_subset hc
  refine ⟨n, fun i ↦ (c i).baseChange (L := L), ?_⟩
  rw [closure_extendedRationalPointSet]
  change abelianBaseChangeProjection (L := L) J ⁻¹' T = _
  rw [h, Set.preimage_iUnion]
  simp_rw [RationalAbelianCoset.range_baseChange]

end GeometricCosets

end

end GonalityDensity

#print axioms GonalityDensity.exists_finite_coset_cover_preimage
#print axioms GonalityDensity.mordellLangPointCosetCover_of_finitelyGenerated_after_extension
#print axioms GonalityDensity.mordellLangRationalCosetCover_of_finitelyGenerated_after_algClosure

#print axioms GonalityDensity.evaluateSection_mem_range_abelianCoset_iff
#print axioms GonalityDensity.mordellLangPointCosetCover_of_geometricClosure
#print axioms GonalityDensity.mordellLangRationalCosetCover_of_geometricClosure

#print axioms GonalityDensity.extendedRationalPointSet_eq_preimage
#print axioms GonalityDensity.closure_extendedRationalPointSet
#print axioms GonalityDensity.RationalAbelianCoset.range_baseChange
#print axioms GonalityDensity.mordellLangRationalCosetCover_iff_geometricClosure
