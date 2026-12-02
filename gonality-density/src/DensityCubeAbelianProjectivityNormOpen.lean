import DensityCubeAbelianProjectivityCoverage
import DensityCubeProductCharts

/-! # Affine slices of the open defined by a finite family of translates -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section PointSlice

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
  (a : S ⟶ X) (ha : a ≫ f = 𝟙 S)

/-- Fixing a point of the first factor defines the corresponding scheme slice. -/
def productPointSlice : Y ⟶ pullback f g :=
  pullback.lift (g ≫ a) (𝟙 Y) (by simp [ha])

@[reassoc (attr := simp)]
theorem productPointSlice_fst : productPointSlice f g a ha ≫ pullback.fst f g = g ≫ a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem productPointSlice_snd : productPointSlice f g a ha ≫ pullback.snd f g = 𝟙 Y :=
  pullback.lift_snd _ _ _

/-- Any scheme point over the fixed rational section is recovered from the other coordinate. -/
theorem eq_productPointSlice_of_fst_mem_range
    (x : ↥(pullback f g : Scheme.{u})) (hx : pullback.fst f g x ∈ Set.range a) :
    x = productPointSlice f g a ha (pullback.snd f g x) := by
  let t := productPointSlice f g a ha
  have hcart : IsPullback t g (pullback.fst f g) a := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f g) (h₂₂ := f) (v₁₃ := g) ?_ ?_
      (IsPullback.of_hasPullback f g).flip
    · rw [productPointSlice_snd, ha]
      exact IsPullback.of_id_fst
    · exact productPointSlice_fst f g a ha
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hcart x y hy.symm
  change t z = x at hz
  rw [← hz]
  change t z = t (pullback.snd f g (t z))
  have hs : pullback.snd f g (t z) = z := by
    change (t ≫ pullback.snd f g) z = z
    rw [show t ≫ pullback.snd f g = 𝟙 _ from productPointSlice_snd f g a ha]
    rfl
  rw [hs]

end PointSlice

private theorem closedPoint_of_finite_closedImage {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g]
    {x : X} (hx : IsClosed ({g x} : Set Y)) : IsClosed ({x} : Set X) := by
  refine closure_subset_iff_isClosed.mp fun y hy ↦ ?_
  have hs := specializes_iff_mem_closure.mpr hy
  have h := (hs.map g.continuous).mem_closed hx (Set.mem_singleton _)
  have he : g y = g x := Set.mem_singleton_iff.mp h
  exact Set.mem_singleton_iff.mpr
    ((g.isDiscrete_preimage_singleton (g x)).eq_of_specializes hs rfl he).symm

variable {k : Type u} [Field k] (A : AbelianVariety k)
    (P : AbelianFiniteFlatParameter A)

local notation "B" => Spec (.of k)
local notation "V" => Spec (.of (Localization.Away P.denominator))
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "W" => P.chart
local notation "p" => P.parameterMap
local notation "j" => P.immersion
local notation "G" => A.toOver
local notation "f" => (G).hom
local notation "w" => (p) ≫ (b)
local notation "Src" => (pullback (w) (f) : Scheme)
local notation "Tgt" => (pullback (b) (f) : Scheme)

/-- The finite parameter map after product with the abelian variety. -/
def abelianParameterProjection : (Src) ⟶ (Tgt) :=
  cubeBaseChangeMap (f) (p) rfl

theorem isFinite_abelianParameterProjection :
    IsFinite (abelianParameterProjection A P) := by
  have := P.parameterMap_finite
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_cubeBaseChangeMap (f) (p) rfl).flip inferInstance

/-- Multiply the point from the parameter chart with the second coordinate. -/
def abelianParameterMultiplication : (Src) ⟶ A.toScheme :=
  cubeProductMap (j) (𝟙 A.toScheme) P.commutes (Category.id_comp (f)) ≫
    (μ[(G)]).left

/-- The open where all points in the finite fibre give a translate lying in the original open. -/
def abelianParameterNormOpen (U : A.toScheme.Opens) : (Tgt).Opens :=
  ⟨((abelianParameterProjection A P) ''
    ((abelianParameterMultiplication A P) ⁻¹ᵁ U : Set (Src))ᶜ)ᶜ, by
      have := isFinite_abelianParameterProjection A P
      exact ((abelianParameterProjection A P).isClosedMap _
        ((abelianParameterMultiplication A P) ⁻¹ᵁ U).isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_abelianParameterNormOpen_iff (U : A.toScheme.Opens) (y : Tgt) :
    y ∈ abelianParameterNormOpen A P U ↔
      ∀ z : Src, abelianParameterProjection A P z = y →
        abelianParameterMultiplication A P z ∈ U := by
  change y ∉ (abelianParameterProjection A P) '' ((abelianParameterMultiplication A P) ⁻¹ᵁ U :
    Set (Src))ᶜ ↔ _
  classical
  constructor
  · intro h z hz
    by_contra hn
    exact h ⟨z, hn, hz⟩
  · rintro h ⟨z, hn, hz⟩
    exact hn (h z hz)

variable [IsAlgClosed k]

/-- The parameter fibre is indexed by its underlying points, each of which corresponds to an
actual rational section over an algebraically closed field. -/
private theorem exists_rational_chart_point
    (v : B ⟶ V) (hv : v ≫ (b) = 𝟙 _) (z : W) (hz : p z = v (IsLocalRing.closedPoint k)) :
    ∃ u : B ⟶ W, u ≫ (w) = 𝟙 _ ∧ u (IsLocalRing.closedPoint k) = z := by
  have := P.parameterMap_finite
  have hb : LocallyOfFiniteType (b) := by
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : LocallyOfFiniteType (w) := inferInstance
  have hV : IsClosed ({v (IsLocalRing.closedPoint k)} : Set V) :=
    ((pointEquivClosedPoint (b)) ⟨v, hv⟩).property
  have hzClosed := closedPoint_of_finite_closedImage (p) (hz.symm ▸ hV)
  let u := (pointEquivClosedPoint (w)).symm ⟨z, hzClosed⟩
  exact ⟨u.val, u.property,
    congrArg Subtype.val ((pointEquivClosedPoint (w)).apply_symm_apply ⟨z, hzClosed⟩)⟩

private theorem abelianParameterProjection_comp_slice
    (u : B ⟶ W) (hu : u ≫ (w) = 𝟙 _)
    (v : B ⟶ V) (hv : v ≫ (b) = 𝟙 _) (hvu : u ≫ (p) = v) :
    productPointSlice (w) (f) u hu ≫ abelianParameterProjection A P =
      productPointSlice (b) (f) v hv := by
  apply pullback.hom_ext <;> simp [abelianParameterProjection, hvu]

/-- Restricting the multiplication map to a rational chart point acts by left translation. -/
theorem abelianParameterMultiplication_comp_slice (u : B ⟶ W) (hu : u ≫ (w) = 𝟙 _) :
    productPointSlice (w) (f) u hu ≫ abelianParameterMultiplication A P =
      (leftTranslation (Over.homMk (u ≫ (j)) (by rw [Category.assoc, P.commutes]; exact hu) :
        𝟙_ (Over B) ⟶ G)).hom.left := by
  let t : 𝟙_ (Over B) ⟶ G :=
    Over.homMk (u ≫ (j)) (by rw [Category.assoc, P.commutes]; exact hu)
  change _ = (leftTranslation t).hom.left
  rw [leftTranslation_hom, Hom.mul_def]
  change _ = (lift (toUnit (G) ≫ t) (𝟙 (G))).left ≫ (μ[(G)]).left
  rw [abelianParameterMultiplication, ← Category.assoc]
  apply congrArg (· ≫ (μ[(G)]).left)
  apply pullback.hom_ext
  · rw [Category.assoc, cubeProductMap_fst, ← Category.assoc, productPointSlice_fst]
    rw [Over.lift_left, pullback.lift_fst]
    rfl
  · rw [Category.assoc, cubeProductMap_snd, ← Category.assoc, productPointSlice_snd]
    rw [Over.lift_left, pullback.lift_snd]
    rfl

private theorem locallyOfFiniteType_parameter :
    LocallyOfFiniteType (b) := by
  rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

private theorem abelianParameter_slice_condition
    (U : A.toScheme.Opens) (v : B ⟶ V) (hv : v ≫ (b) = 𝟙 _)
    {x : A.toScheme} :
    productPointSlice (b) (f) v hv x ∈ abelianParameterNormOpen A P U ↔
      ∀ (u : B ⟶ W) (hu : u ≫ (w) = 𝟙 _), u ≫ (p) = v →
        (leftTranslation (Over.homMk (u ≫ (j)) (by rw [Category.assoc, P.commutes]; exact hu) :
          𝟙_ (Over B) ⟶ G)).hom.left x ∈ U := by
  let β := productPointSlice (b) (f) v hv
  let q := abelianParameterProjection A P
  let m := abelianParameterMultiplication A P
  have hb := locallyOfFiniteType_parameter A P
  rw [mem_abelianParameterNormOpen_iff]
  constructor
  · intro h u hu hp
    let α := productPointSlice (w) (f) u hu
    have hq : q (α x) = β x := by
      rw [← Scheme.Hom.comp_apply, abelianParameterProjection_comp_slice A P u hu v hv hp]
    have hEq := congrArg (fun e : A.toScheme ⟶ A.toScheme ↦ e x)
      (abelianParameterMultiplication_comp_slice A P u hu)
    rw [Scheme.Hom.comp_apply] at hEq
    exact hEq ▸ h (α x) hq
  · intro h z hz
    let u₀ := pullback.fst (w) (f) z
    have hpz : p u₀ = v (IsLocalRing.closedPoint k) := by
      have he := congrArg (pullback.fst (b) (f)) hz
      change pullback.fst (b) (f) (q z) = pullback.fst (b) (f) (β x) at he
      have eqFst : q ≫ pullback.fst (b) (f) = pullback.fst (w) (f) ≫ (p) :=
        cubeBaseChangeMap_fst (f) (p) rfl
      have eqSlice : β ≫ pullback.fst (b) (f) = (f) ≫ v :=
        productPointSlice_fst (b) (f) v hv
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, eqFst, eqSlice,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
      have hpt : (f) x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      exact hpt ▸ he
    obtain ⟨u, hu, hu₀⟩ := exists_rational_chart_point A P v hv u₀ hpz
    have hp : u ≫ (p) = v := ext_of_apply_closedPoint_eq (b)
      ((Category.assoc u (p) (b)).trans hu) hv
      (by rw [Scheme.Hom.comp_apply, hu₀, hpz])
    have hSnd : pullback.snd (w) (f) z = x := by
      have he := congrArg (pullback.snd (b) (f)) hz
      change pullback.snd (b) (f) (q z) = pullback.snd (b) (f) (β x) at he
      have eqSnd : q ≫ pullback.snd (b) (f) = pullback.snd (w) (f) :=
        cubeBaseChangeMap_snd (f) (p) rfl
      have eqSlice : β ≫ pullback.snd (b) (f) = 𝟙 A.toScheme :=
        productPointSlice_snd (b) (f) v hv
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, eqSnd, eqSlice] at he
      exact he
    have hZ : z = productPointSlice (w) (f) u hu x := by
      simpa only [hSnd] using
        eq_productPointSlice_of_fst_mem_range (w) (f) u hu z ⟨_, hu₀⟩
    change m z ∈ U
    rw [hZ, ← Scheme.Hom.comp_apply, abelianParameterMultiplication_comp_slice]
    exact h u hu hp

/-- The inverse image of the norm open along a rational parameter is an affine open:
it is the intersection of finitely many translates of the chosen affine open. -/
theorem isAffineOpen_parameterSlice_preimage_normOpen
    {U : A.toScheme.Opens} (hU : IsAffineOpen U)
    (v : B ⟶ V) (hv : v ≫ (b) = 𝟙 _) :
    IsAffineOpen ((productPointSlice (b) (f) v hv) ⁻¹ᵁ abelianParameterNormOpen A P U) := by
  classical
  have := P.parameterMap_finite
  have hSurj := P.parameterMap_surjective
  have hb := locallyOfFiniteType_parameter A P
  let I := {z : W // p z = v (IsLocalRing.closedPoint k)}
  have hFin : Finite I := (p).finite_preimage_singleton (v (IsLocalRing.closedPoint k))
  have hI : Nonempty I := ⟨⟨(hSurj.surj _).choose, (hSurj.surj _).choose_spec⟩⟩
  choose u hu hEval using fun i : I ↦ exists_rational_chart_point A P v hv i.val i.property
  let t (i : I) : 𝟙_ (Over B) ⟶ G :=
    Over.homMk (u i ≫ (j)) (by rw [Category.assoc, P.commutes]; exact hu i)
  let O (i : I) : A.toScheme.Opens := (leftTranslation (t i)).hom.left ⁻¹ᵁ U
  have hp (i : I) : u i ≫ (p) = v :=
    ext_of_apply_closedPoint_eq (b) ((Category.assoc (u i) (p) (b)).trans (hu i)) hv
      (by rw [Scheme.Hom.comp_apply, hEval i, i.property])
  have hOpen : ((productPointSlice (b) (f) v hv) ⁻¹ᵁ abelianParameterNormOpen A P U) =
      ⨅ i, O i := by
    ext x
    change productPointSlice (b) (f) v hv x ∈ abelianParameterNormOpen A P U ↔
      x ∈ (↑(⨅ i, O i) : Set A.toScheme)
    rw [Opens.coe_iInf, Set.mem_iInter]
    rw [abelianParameter_slice_condition]
    refine ⟨fun h i ↦ h (u i) (hu i) (hp i), fun h u' hu' hp' ↦ ?_⟩
    let i : I := ⟨u' (IsLocalRing.closedPoint k), by
      rw [← Scheme.Hom.comp_apply, hp']⟩
    have he : u i = u' := ext_of_apply_closedPoint_eq (w) (hu i) hu' (hEval i)
    let t' : 𝟙_ (Over B) ⟶ G :=
      Over.homMk (u' ≫ (j)) (by rw [Category.assoc, P.commutes]; exact hu')
    have ht : t i = t' := by
      ext
      exact congrArg (· ≫ (j)) he
    change (leftTranslation t').hom.left x ∈ U
    rw [← ht]
    exact h i
  rw [hOpen]
  have hD := isClosedImmersion_diagonal_abelianVariety A
  refine IsAffineOpen.iInf fun i ↦ ?_
  have hIso : IsIso (leftTranslation (t i)).hom.left :=
    inferInstanceAs (IsIso (((Over.forget _).mapIso (leftTranslation (t i))).hom))
  exact hU.preimage _

/-- For every closed point of the abelian variety, one rational parameter slice of the
norm open contains it. -/
theorem exists_abelianParameterNormOpen_slice_mem {U : A.toScheme.Opens}
    (hne : (U : Set A.toScheme).Nonempty) {x : A.toScheme}
    (hx : IsClosed ({x} : Set A.toScheme)) :
    ∃ (v : B ⟶ V) (hv : v ≫ (b) = 𝟙 _),
      (productPointSlice (b) (f) v hv) x ∈ abelianParameterNormOpen A P U := by
  let a := (pointEquivClosedPoint (f)).symm ⟨x, hx⟩
  have ha : a.val (IsLocalRing.closedPoint k) = x :=
    congrArg Subtype.val ((pointEquivClosedPoint (f)).apply_symm_apply ⟨x, hx⟩)
  let a' : 𝟙_ (Over B) ⟶ G := Over.homMk a.val a.property
  obtain ⟨v, hv, hsub⟩ := exists_rational_parameter_whole_translated_fibre A P hne a'
  refine ⟨v, hv, (abelianParameter_slice_condition A P U v hv).mpr ?_⟩
  intro u hu hp
  let t : 𝟙_ (Over B) ⟶ G :=
    Over.homMk (u ≫ (j)) (by rw [Category.assoc, P.commutes]; exact hu)
  have he : a' ≫ (leftTranslation t).hom = t ≫ (leftTranslation a').hom := by
    rw [comp_leftTranslation_hom, comp_leftTranslation_hom,
      show toUnit (𝟙_ (Over B)) = 𝟙 _ from Subsingleton.elim _ _,
      Category.id_comp, Category.id_comp, mul_comm]
  have hev := congrArg (fun d : 𝟙_ (Over B) ⟶ G ↦ d.left (IsLocalRing.closedPoint k)) he
  change (a.val ≫ (leftTranslation t).hom.left) (IsLocalRing.closedPoint k) =
    (u ≫ (j) ≫ (leftTranslation a').hom.left) (IsLocalRing.closedPoint k) at hev
  simp only [Scheme.Hom.comp_apply, ha] at hev
  change (leftTranslation t).hom.left x ∈ U
  rw [hev]
  exact hsub (u (IsLocalRing.closedPoint k)) (by rw [← Scheme.Hom.comp_apply, hp])

#print axioms eq_productPointSlice_of_fst_mem_range
#print axioms mem_abelianParameterNormOpen_iff
#print axioms isAffineOpen_parameterSlice_preimage_normOpen
#print axioms exists_abelianParameterNormOpen_slice_mem

end
end GonalityDensity
