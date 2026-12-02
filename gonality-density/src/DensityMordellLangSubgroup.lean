import DensityMordellLang
import Lemma43Intersection
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Algebraic closures of subgroups of rational points

The abstract subgroup formulation of Mordell–Lang gives cosets of subgroups of
the group of rational points. The reduced Zariski closure of such a subgroup is
a genuine closed subgroup scheme.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k]

private abbrev base := Spec (.of k)

/-- The underlying point of a rational section. -/
def evaluateSection {P : Over (base (k := k))}
    (x : 𝟙_ (Over (base (k := k))) ⟶ P) : P.left :=
  x.left (IsLocalRing.closedPoint k)

@[simp]
theorem evaluateSection_comp {P Q : Over (base (k := k))}
    (x : 𝟙_ (Over (base (k := k))) ⟶ P) (f : P ⟶ Q) :
    evaluateSection (x ≫ f) = f.left (evaluateSection x) := rfl

section Product

variable {A B : Over (base (k := k))}

/-- Products of two Zariski-dense sets of rational sections are dense in the
scheme fibre product. Its points are not assumed to be pairs of scheme points. -/
theorem dense_product_of_rational_sections
    [UniversallyOpen B.hom]
    (P : Set (𝟙_ (Over (base (k := k))) ⟶ A))
    (Q : Set (𝟙_ (Over (base (k := k))) ⟶ B))
    (hP : Dense (evaluateSection '' P)) (hQ : Dense (evaluateSection '' Q)) :
    Dense {z : ↥(A ⊗ B).left | ∃ a ∈ P, ∃ b ∈ Q, evaluateSection (lift a b) = z} := by
  let π := pullback.fst A.hom B.hom
  apply dense_iff_inter_open.mpr
  intro W hW hne
  have hOpen : IsOpen (π '' W) := π.isOpenMap W hW
  obtain ⟨_, ⟨a, haP, rfl⟩, ⟨z, hz, he⟩⟩ :=
    hP.exists_mem_open hOpen (hne.image π)
  have haBase : a.left ≫ A.hom = 𝟙 (base (k := k)) := a.w
  let fibre := productFiber A.hom B.hom a.left haBase
  have H := isPullback_productFiber A.hom B.hom a.left haBase
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback H z (IsLocalRing.closedPoint k)
    (by exact he)
  have hwW : w ∈ fibre ⁻¹' W := by
    change fibre w ∈ W
    rw [show fibre w = z from hw]
    exact hz
  obtain ⟨_, ⟨b, hbQ, rfl⟩, hb⟩ := hQ.exists_mem_open
    (hW.preimage fibre.continuous) ⟨w, hwW⟩
  let fibreOver : B ⟶ A ⊗ B := lift (toUnit B ≫ a) (𝟙 B)
  have hfibreOver : fibreOver.left = fibre := rfl
  have hcomp : b ≫ fibreOver = lift a b := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [fibreOver]
  have hp : fibre (evaluateSection b) = evaluateSection (lift a b) := by
    rw [← hfibreOver, ← hcomp, evaluateSection_comp]
  exact ⟨fibre (evaluateSection b), hb, a, haP, b, hbQ, hp.symm⟩

end Product

variable (J : AbelianVariety k)
variable (H : Subgroup (𝟙_ (Over (base (k := k))) ⟶ J.toOver))

/-- The reduced closed subscheme on the Zariski closure of a subgroup of rational sections. -/
def rationalSubgroupClosureIdeal : J.toScheme.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨closure (evaluateSection '' (H : Set _)), isClosed_closure⟩

/-- The reduced closure with its structure map to the ground field. -/
def rationalSubgroupClosure : Over (base (k := k)) :=
  Over.mk ((rationalSubgroupClosureIdeal J H).subschemeι ≫ J.toOver.hom)

/-- The inclusion of the reduced closure into the abelian variety. -/
def rationalSubgroupClosureInclusion : rationalSubgroupClosure J H ⟶ J.toOver :=
  Over.homMk (rationalSubgroupClosureIdeal J H).subschemeι

instance : IsClosedImmersion (rationalSubgroupClosureInclusion J H).left :=
  inferInstanceAs (IsClosedImmersion (rationalSubgroupClosureIdeal J H).subschemeι)

instance rationalSubgroupClosure_isReduced : IsReduced (rationalSubgroupClosure J H).left := by
  change IsReduced (rationalSubgroupClosureIdeal J H).subscheme
  unfold rationalSubgroupClosureIdeal
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

theorem range_rationalSubgroupClosureInclusion :
    Set.range (rationalSubgroupClosureInclusion J H).left =
      closure (evaluateSection '' (H : Set _)) := by
  change Set.range (rationalSubgroupClosureIdeal J H).subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

private theorem dense_restricted_sections :
    Dense (evaluateSection '' {s : 𝟙_ (Over (base (k := k))) ⟶ rationalSubgroupClosure J H |
      s ≫ rationalSubgroupClosureInclusion J H ∈ H}) := by
  let i := rationalSubgroupClosureInclusion J H
  let T := evaluateSection '' {s : 𝟙_ (Over (base (k := k))) ⟶ rationalSubgroupClosure J H |
    s ≫ i ∈ H}
  have heq : i.left '' T = evaluateSection '' (H : Set _) := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s ≫ i, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      let s₀ : Spec (.of k) ⟶ J.toScheme := s.left
      have hr : Set.range s₀ ⊆ Set.range i.left := by
        rintro _ ⟨y, rfl⟩
        have hy : y = IsLocalRing.closedPoint k := Subsingleton.elim _ _
        rw [hy, show Set.range i.left = closure (evaluateSection '' (H : Set _))
          from range_rationalSubgroupClosureInclusion J H]
        exact subset_closure ⟨s, hs, rfl⟩
      obtain ⟨v, hv, _⟩ := existsUnique_lift_closedImmersion_of_range_subset s₀ i.left hr
      let s' : 𝟙_ (Over (base (k := k))) ⟶ rationalSubgroupClosure J H :=
        Over.homMk v (by rw [← Over.w i, ← Category.assoc, hv]; exact Over.w s)
      have hcomp : s' ≫ i = s := Over.OverMorphism.ext hv
      refine ⟨evaluateSection s', ⟨s', ?_, rfl⟩, ?_⟩
      · change s' ≫ i ∈ H
        rwa [hcomp]
      · exact congrArg (fun p : 𝟙_ (Over (base (k := k))) ⟶ J.toOver ↦
          evaluateSection p) hcomp
  have hcl := i.left.isClosedMap.closure_image_eq_of_continuous i.left.continuous T
  rw [heq, ← range_rationalSubgroupClosureInclusion J H] at hcl
  intro x
  obtain ⟨y, hy, hexy⟩ := hcl.le (Set.mem_range_self x)
  exact i.left.isClosedEmbedding.injective hexy ▸ hy

private theorem range_subset_of_dense_image {X Y : Scheme.{u}} (f : X ⟶ Y)
    {S : Set X} (hS : Dense S) {T : Set Y} (hT : IsClosed T)
    (hf : Set.MapsTo f S T) : Set.range f ⊆ T := by
  have hc := closure_minimal hf (hT.preimage f.continuous)
  rw [hS.closure_eq] at hc
  rintro _ ⟨x, rfl⟩
  exact hc (Set.mem_univ x)

set_option backward.isDefEq.respectTransparency.types false in
/-- The reduced Zariski closure of a subgroup of rational points is a closed
subgroup scheme in the actual abelian variety. -/
theorem exists_grpObj_rationalSubgroupClosure [PerfectField k] :
    ∃ _ : GrpObj (rationalSubgroupClosure J H),
      IsMonHom (rationalSubgroupClosureInclusion J H) := by
  let C := rationalSubgroupClosure J H
  let i := rationalSubgroupClosureInclusion J H
  let I := rationalSubgroupClosureIdeal J H
  let P : Set (𝟙_ (Over (base (k := k))) ⟶ C) := {s | s ≫ i ∈ H}
  have hP : Dense (evaluateSection '' P) := dense_restricted_sections J H
  have hclose : (I.support : Set J.toScheme) = closure (evaluateSection '' (H : Set _)) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hι : i.left.ker = I := Scheme.IdealSheafData.ker_subschemeι _
  have hT : IsClosed (I.support : Set J.toScheme) := I.support.isClosed
  have hmem (s : 𝟙_ (Over (base (k := k))) ⟶ J.toOver) (hs : s ∈ H) :
      evaluateSection s ∈ (I.support : Set J.toScheme) := by
    rw [hclose]
    exact subset_closure ⟨s, hs, rfl⟩
  apply (GroupScheme.exists_grpObj_isMonHom_iff_ker_le i).mpr
  rw [hι]
  refine ⟨?_, ?_, ?_⟩
  · let e : Spec (.of k) ⟶ J.toScheme := η[J.toOver].left
    change I ≤ e.ker
    apply Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
    rintro _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [hx]
    exact hmem η[J.toOver] (by simp [MonObj.one_eq_one])
  · have htype : LocallyOfFiniteType C.hom := by
      change LocallyOfFiniteType (I.subschemeι ≫ J.toOver.hom)
      infer_instance
    have : IsLocallyNoetherian (base (k := k)) := by
      change IsLocallyNoetherian (Spec (.of k))
      infer_instance
    have : LocallyOfFinitePresentation C.hom := inferInstance
    have : IsReduced C.left := rationalSubgroupClosure_isReduced J H
    have : IsReduced (C ⊗ C).left :=
      isReduced_pullback_of_perfectField C.hom C.hom
    apply Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
    apply range_subset_of_dense_image _ (dense_product_of_rational_sections P P hP hP) hT
    rintro _ ⟨s, hs, t, ht, rfl⟩
    have hmul : lift s t ≫ (i ⊗ₘ i) ≫ μ[J.toOver] = (s ≫ i) * (t ≫ i) := by
      rw [← Category.assoc, lift_map, Hom.mul_def]
    simpa only [← hmul, evaluateSection_comp, Over.comp_left, Scheme.Hom.comp_apply] using
      hmem _ (H.mul_mem hs ht)
  · apply Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
    apply range_subset_of_dense_image _ hP hT
    rintro _ ⟨s, hs, rfl⟩
    simpa only [Hom.inv_def, Category.assoc, evaluateSection_comp, Over.comp_left,
      Scheme.Hom.comp_apply] using
      hmem _ (H.inv_mem hs)

private theorem ker_le_of_range_subset_open {X Y Z : Scheme.{u}} (j : Y ⟶ Z) (f : X ⟶ Z)
    [IsOpenImmersion j] (hf : Set.range f ⊆ Set.range j) : j.ker ≤ f.ker := by
  rw [← IsOpenImmersion.lift_fac j f hf]
  exact (IsOpenImmersion.lift j f hf).le_ker_comp j

set_option backward.isDefEq.respectTransparency.types false in
/-- The identity component of a smooth proper group scheme over a field is an
abelian variety. Its underlying points are the actual connected component of the identity. -/
theorem exists_abelian_identity_component (P : Over (base (k := k))) [GrpObj P]
    [IsProper P.hom] [Smooth P.hom] [LocallyConnectedSpace P.left] :
    ∃ (A : AbelianVariety k) (i : A.toOver ⟶ P), IsMonHom i ∧ IsClosedImmersion i.left ∧
      Set.range i.left = connectedComponent (evaluateSection η[P]) := by
  let z := evaluateSection η[P]
  let U := P.left.connectedComponentOpen z
  let B := Over.mk (U.ι ≫ P.hom)
  let i : B ⟶ P := Over.homMk U.ι
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion U.ι)
  have hi : Set.range i.left = connectedComponent z := by
    change Set.range U.ι = connectedComponent z
    rw [Scheme.Opens.range_ι]
    rfl
  let e : Spec (.of k) ⟶ P.left := η[P].left
  have he : Set.range e ⊆ Set.range i.left := by
    rintro _ ⟨w, rfl⟩
    have hw : w = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [hw, hi]
    exact mem_connectedComponent
  let β₀ := IsOpenImmersion.lift i.left e he
  have hβ₀ : β₀ ≫ i.left = e := IsOpenImmersion.lift_fac i.left e he
  let β : 𝟙_ (Over (base (k := k))) ⟶ B := Over.homMk β₀ (by
    rw [← Over.w i, ← Category.assoc, hβ₀]
    exact Over.w η[P])
  have hβ : β ≫ i = η[P] := Over.OverMorphism.ext hβ₀
  have hP : IsProper B.hom := inferInstanceAs (IsProper (U.ι ≫ P.hom))
  have hSmooth : Smooth B.hom := inferInstanceAs (Smooth (U.ι ≫ P.hom))
  have hB : ConnectedSpace B.left := inferInstanceAs (ConnectedSpace U.toScheme)
  have hbase : β₀ ≫ B.hom = 𝟙 (base (k := k)) := Over.w β
  have hgeom : GeometricallyConnected B.hom := geometricallyConnected_of_section hbase
  have hProd : ConnectedSpace (B ⊗ B).left := by
    change ConnectedSpace ↥(pullback B.hom B.hom)
    let g := pullback.snd B.hom B.hom
    have : GeometricallyConnected g := inferInstanceAs
      (GeometricallyConnected (pullback.snd B.hom B.hom))
    have : Smooth g := inferInstanceAs (Smooth (pullback.snd B.hom B.hom))
    exact GeometricallyConnected.connectedSpace g g.isOpenMap
  let m : B ⊗ B ⟶ P := (i ⊗ₘ i) ≫ μ[P]
  have hm : lift β β ≫ m = η[P] := by
    rw [show m = (i ⊗ₘ i) ≫ μ[P] from rfl, ← Category.assoc, lift_map, hβ, ← Hom.mul_def]
    simp [MonObj.one_eq_one]
  have hmz : z ∈ Set.range m.left := ⟨evaluateSection (lift β β), by
    simpa only [evaluateSection_comp] using congrArg evaluateSection hm⟩
  let v : B ⟶ P := i ≫ ι[P]
  have hv : β ≫ v = η[P] := by
    rw [show v = i ≫ ι[P] from rfl, ← Category.assoc, hβ, GrpObj.one_inv]
  have hvz : z ∈ Set.range v.left := ⟨evaluateSection β, by
    simpa only [evaluateSection_comp] using congrArg evaluateSection hv⟩
  have hKernel := ker_le_of_range_subset_open i.left e he
  have hmKernel : i.left.ker ≤ m.left.ker := ker_le_of_range_subset_open i.left m.left (by
    rw [hi]
    exact (isPreconnected_range m.left.continuous).subset_connectedComponent hmz)
  have hvKernel : i.left.ker ≤ v.left.ker := ker_le_of_range_subset_open i.left v.left (by
    rw [hi]
    exact (isPreconnected_range v.left.continuous).subset_connectedComponent hvz)
  let G := GroupScheme.grpObjOfClosedImmersion i hKernel hmKernel hvKernel
  let A : AbelianVariety k := ⟨B, G, hP, inferInstance⟩
  exact ⟨A, i, GroupScheme.isMonHom_grpObjOfClosedImmersion i hKernel hmKernel hvKernel,
    inferInstance, hi⟩

theorem range_leftTranslation_comp_of_connectedComponent
    {P : Over (base (k := k))} [GrpObj P] {B : Over (base (k := k))} (j : B ⟶ P)
    (hj : Set.range j.left = connectedComponent (evaluateSection η[P]))
    (a : 𝟙_ (Over (base (k := k))) ⟶ P) :
    Set.range (j ≫ (leftTranslation a).hom).left = connectedComponent (evaluateSection a) := by
  let e := (Over.forget (base (k := k))).mapIso (leftTranslation a)
  have he : e.hom (evaluateSection η[P]) = evaluateSection a := by
    have h : η[P] ≫ (leftTranslation a).hom = a := by
      simp [MonObj.one_eq_one]
    exact congrArg evaluateSection h
  change Set.range (e.hom ∘ j.left) = _
  rw [Set.range_comp, hj]
  change e.hom.homeomorph '' connectedComponent (evaluateSection η[P]) = _
  rw [Homeomorph.image_connectedComponent]
  exact congrArg connectedComponent he

set_option backward.isDefEq.respectTransparency.types false in
/-- The Zariski closure of a subgroup of rational points is a finite union of
rational translates of its abelian identity component. -/
theorem exists_abelianCosets_rationalSubgroupClosure [PerfectField k] :
    ∃ (n : ℕ) (a : Fin n → RationalAbelianCoset J),
      (⋃ j, Set.range (a j).embedding.left) = closure (evaluateSection '' (H : Set _)) := by
  classical
  let P := rationalSubgroupClosure J H
  let jP := rationalSubgroupClosureInclusion J H
  obtain ⟨hG, hι⟩ := exists_grpObj_rationalSubgroupClosure J H
  let hGrp : GrpObj P := hG
  have : IsMonHom jP := hι
  have : IsProper P.hom := by
    change IsProper ((rationalSubgroupClosureIdeal J H).subschemeι ≫ J.toOver.hom)
    infer_instance
  have : IsReduced P.left := rationalSubgroupClosure_isReduced J H
  have : GeometricallyReduced P.hom :=
    geometricallyReduced_of_perfectField P.hom
  have : GrpObj (Over.mk P.hom) := hGrp
  have : Smooth P.hom := smooth_of_grpObj P.hom
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  obtain ⟨A, i, hi, hiClosed, hiRange⟩ := exists_abelian_identity_component P
  let Components := ConnectedComponents ↥P.left
  have hP := dense_restricted_sections J H
  have hr : ∀ C : Components, ∃ a : 𝟙_ (Over (base (k := k))) ⟶ P,
      ConnectedComponents.mk (evaluateSection a) = C := by
    intro C
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨_, ⟨a, _, rfl⟩, ha⟩ := hP.exists_mem_open
      (ConnectedComponents.mk z).opens.isOpen ⟨z, ConnectedComponents.mem_opens.mpr rfl⟩
    exact ⟨a, ConnectedComponents.mem_opens.mp ha⟩
  choose a ha using hr
  have : IsClosedImmersion (i ≫ jP).left := by
    rw [Over.comp_left]
    exact IsClosedImmersion.comp i.left jP.left
  let coset (C : Components) : RationalAbelianCoset J :=
    ⟨A, i ≫ jP, inferInstance, inferInstance, a C ≫ jP⟩
  have hR (C : Components) : Set.range (coset C).embedding.left = jP.left '' (C.opens : Set P.left) := by
    have he : (coset C).embedding = (i ≫ (leftTranslation (a C)).hom) ≫ jP := by
      change (i ≫ jP) ≫ (leftTranslation (a C ≫ jP)).hom =
        (i ≫ (leftTranslation (a C)).hom) ≫ jP
      rw [Category.assoc, ← leftTranslation_hom_comp, Category.assoc]
    rw [he]
    change Set.range (jP.left ∘ (i ≫ (leftTranslation (a C)).hom).left) = _
    rw [Set.range_comp, range_leftTranslation_comp_of_connectedComponent i hiRange,
      ← ConnectedComponents.coe_opens_mk, ha C]
  let componentFintype : Fintype Components := Fintype.ofFinite _
  let e := Fintype.equivFin Components
  refine ⟨_, fun j ↦ coset (e.symm j), ?_⟩
  rw [← range_rationalSubgroupClosureInclusion J H]
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro j
    exact (hR (e.symm j)).trans_subset (Set.image_subset_range _ _)
  · rintro _ ⟨x, rfl⟩
    let C := ConnectedComponents.mk x
    apply Set.mem_iUnion.mpr
    refine ⟨e C, ?_⟩
    change jP.left x ∈ Set.range (coset (e.symm (e C))).embedding.left
    rw [e.symm_apply_apply, hR]
    exact ⟨x, ConnectedComponents.mem_opens.mpr rfl, rfl⟩

private def translateAbelianCoset (c : RationalAbelianCoset J)
    (a : 𝟙_ (Over (base (k := k))) ⟶ J.toOver) : RationalAbelianCoset J :=
  { c with origin := a * c.origin }

private theorem range_translateAbelianCoset (c : RationalAbelianCoset J)
    (a : 𝟙_ (Over (base (k := k))) ⟶ J.toOver) :
    Set.range (translateAbelianCoset J c a).embedding.left =
      (leftTranslation a).hom.left '' Set.range c.embedding.left := by
  have h : (translateAbelianCoset J c a).embedding = c.embedding ≫ (leftTranslation a).hom := by
    change c.inclusion ≫ (leftTranslation (a * c.origin)).hom =
      (c.inclusion ≫ (leftTranslation c.origin).hom) ≫ _
    rw [Category.assoc]
    congr 1
    rw [comp_leftTranslation_hom (leftTranslation c.origin).hom a]
    rw [leftTranslation_hom (a * c.origin), leftTranslation_hom c.origin, MonObj.comp_mul, _root_.mul_assoc]
  rw [h]
  change Set.range ((leftTranslation a).hom.left ∘ c.embedding.left) = _
  exact Set.range_comp _ _

/-- The Zariski closure of an abstract rational coset is a finite union of
rational cosets of actual abelian subvarieties. -/
theorem exists_abelianCosets_closure_rationalCoset [PerfectField k]
    (a : 𝟙_ (Over (base (k := k))) ⟶ J.toOver) :
    ∃ (n : ℕ) (c : Fin n → RationalAbelianCoset J),
      (⋃ j, Set.range (c j).embedding.left) =
        closure ((fun s ↦ evaluateSection (a * s)) '' (H : Set _)) := by
  obtain ⟨n, c, hc⟩ := exists_abelianCosets_rationalSubgroupClosure J H
  let e := ((Over.forget (base (k := k))).mapIso (leftTranslation a)).hom.homeomorph
  refine ⟨n, fun j ↦ translateAbelianCoset J (c j) a, ?_⟩
  simp_rw [range_translateAbelianCoset]
  rw [← Set.image_iUnion, hc]
  change e '' closure (evaluateSection '' (H : Set _)) = _
  rw [Homeomorph.image_closure, Set.image_image]
  congr 1
  apply Set.image_congr
  intro s _
  have hs : s ≫ (leftTranslation a).hom = a * s := by
    simp
  exact congrArg evaluateSection hs

/-- The formulation of Mordell–Lang using abstract subgroups of the group of
rational points. Multiplicative notation encodes the group law of the abelian variety. -/
def MordellLangPointCosetCover : Prop :=
  ∀ Z : Set J.toScheme, IsClosed Z →
    ∃ (n : ℕ) (a : Fin n → (𝟙_ (Over (base (k := k))) ⟶ J.toOver))
      (h : Fin n → Subgroup (𝟙_ (Over (base (k := k))) ⟶ J.toOver)),
      (∀ i, (fun s ↦ evaluateSection (a i * s)) '' (h i : Set _) ⊆ Z) ∧
      Z ∩ rationalPointSet J.toOver ⊆ ⋃ i, (fun s ↦ evaluateSection (a i * s)) '' (h i : Set _)

set_option backward.isDefEq.respectTransparency.types false in
/-- The classical rational-point coset cover implies the scheme-theoretic
abelian-coset cover required in the Picard argument. -/
theorem mordellLangRationalCosetCover_of_point_coset_cover [PerfectField k]
    (hML : MordellLangPointCosetCover J) : MordellLangRationalCosetCover J := by
  classical
  intro Z hZ
  obtain ⟨n, a, h, hZc, hCover⟩ := hML Z hZ
  choose m c hc using fun j : Fin n ↦ exists_abelianCosets_closure_rationalCoset J (h j) (a j)
  let I := Σ j : Fin n, Fin (m j)
  let e := Fintype.equivFin I
  refine ⟨_, fun l ↦ c (e.symm l).1 (e.symm l).2, ?_, ?_⟩
  · intro l
    let q := e.symm l
    change Set.range (c q.1 q.2).embedding.left ⊆ Z
    apply Set.Subset.trans (Set.subset_iUnion (fun j ↦ Set.range (c q.1 j).embedding.left) q.2)
    rw [hc]
    exact closure_minimal (hZc _) hZ
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hCover hx)
    have hClosed := subset_closure hj
    rw [← hc] at hClosed
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hClosed
    apply Set.mem_iUnion.mpr
    refine ⟨e ⟨j, l⟩, ?_⟩
    change x ∈ Set.range (c (e.symm (e ⟨j, l⟩)).1 (e.symm (e ⟨j, l⟩)).2).embedding.left
    rw [e.symm_apply_apply]
    exact hl

#print axioms dense_product_of_rational_sections
#print axioms exists_grpObj_rationalSubgroupClosure
#print axioms exists_abelian_identity_component
#print axioms exists_abelianCosets_rationalSubgroupClosure
#print axioms mordellLangRationalCosetCover_of_point_coset_cover

end
end GonalityDensity
