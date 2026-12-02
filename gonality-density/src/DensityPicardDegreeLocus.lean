import DensityPicardLocalNoetherianModel
import DensityPicardAffineRepresentatives
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.PicardFunctor.DegreeComponent

/-!
# Local constancy of relative Picard degree

The degree of a Picard section is locally constant on arbitrary tests for a
smooth proper geometrically integral curve finite over the projective line.
Over an affine fppf representative, twist into two globally generated line
bundles and use the local effective divisors of those bundles to read off
their constant degrees. Descent then gives the degree loci on the test.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section LineBundle

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

set_option backward.isDefEq.respectTransparency false in
omit [IsNoetherianRing R] [IsProper (C ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))] in
private theorem lineBundlePicardClass_tensorProduct {T : Over S}
    (L M : InvertibleSheaf (pullback T.hom f)) :
    lineBundlePicardClass f (L.tensorProduct M) =
      lineBundlePicardClass f L + lineBundlePicardClass f M := by
  unfold lineBundlePicardClass
  rw [LineBundleClass.mk_tensorProduct, relativePicardAddPresheafMk_mul, map_add]

set_option backward.isDefEq.respectTransparency false in
omit [IsNoetherianRing R] in
private theorem relativePicardClass_effectiveDivisor_mem_degree {T : Over S} {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T)) :
    lineBundlePicardClass f (effectiveDivisorAssociatedLineBundle f D) ∈ (Pic d).obj (op T) := by
  unfold lineBundlePicardClass effectiveDivisorAssociatedLineBundle
  rw [← LineBundleClass.inv_mk]
  exact relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_of_mem f D.property

set_option backward.isDefEq.respectTransparency false in
omit [IsNoetherianRing R] in
private theorem exists_open_degree_of_globallyGenerated {T : Over S}
    (L : InvertibleSheaf (pullback T.hom f)) (hL : L.IsGloballyGenerated) (t : T.left) :
    ∃ (V : Over S) (a : V ⟶ T) (_ : IsOpenImmersion a.left)
      (_ : t ∈ Set.range a.left) (d : ℕ),
      (PicF).obj.map a.op (lineBundlePicardClass f L) ∈ (Pic d).obj (op V) := by
  obtain ⟨V, a, ha, hta, d, D, hD⟩ :=
    exists_local_degreeDivisor_of_globallyGenerated f L hL t
  refine ⟨V, a, ha, hta, d, ?_⟩
  rw [lineBundlePicardClass_map]
  unfold lineBundlePicardClass
  rw [← LineBundleClass.pullback_mk, ← hD]
  exact relativePicardClass_effectiveDivisor_mem_degree D

include π in
omit [π.IsOver (Spec (.of R))] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- An affine test carrying an actual line bundle has a Zariski neighborhood
of each point on which the Picard degree of that bundle is constant. -/
theorem exists_open_constant_degree_of_affine_lineBundle {T : Over S} [IsAffine T.left]
    (L : InvertibleSheaf (pullback T.hom f)) (t : T.left) :
    ∃ (V : Over S) (a : V ⟶ T) (_ : IsOpenImmersion a.left)
      (_ : t ∈ Set.range a.left) (d : ℤ),
      (PicF).obj.map a.op (lineBundlePicardClass f L) ∈ (Pic d).obj (op V) := by
  obtain ⟨A, hA⟩ := exists_isAmple_lineBundle_of_finite_to_projectiveLine π
  let g := pullback.snd T.hom f
  have : IsAffineHom T.hom := isAffineHom_of_isAffine _
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom f) (P := @IsAffineHom) ‹_›
  let AT := (InvertibleSheaf.pullback g).obj A
  have hAT : (LineBundleClass.mk AT).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hA.pullback g
  obtain ⟨n, hn⟩ := AT.exists_isGloballyGenerated_tensorPow hAT
  obtain ⟨m, hm⟩ := AT.exists_isGloballyGenerated_tensorProduct_tensorPow hAT L
  let M := TauCeti.tensorPow AT (max m n)
  obtain ⟨U, a, ha, ⟨x, hx⟩, e, he⟩ :=
    exists_open_degree_of_globallyGenerated M (hn _ (le_max_right _ _)) t
  let N := L.tensorProduct M
  let N' := (InvertibleSheaf.pullback ((Over.pullback f).map a).left).obj N
  have hN' : N'.IsGloballyGenerated := (hm _ (le_max_left _ _)).pullback _
  obtain ⟨V, b, hb, ⟨y, hy⟩, d, hd⟩ := exists_open_degree_of_globallyGenerated N' hN' x
  have hba : IsOpenImmersion (b ≫ a).left :=
    inferInstanceAs (IsOpenImmersion (b.left ≫ a.left))
  refine ⟨V, b ≫ a, hba, ⟨y, ?_⟩, (d : ℤ) - (e : ℤ), ?_⟩
  · change a.left (b.left y) = t
    rw [hy, hx]
  have hd' : (PicF).obj.map (b ≫ a).op (lineBundlePicardClass f N) ∈ (Pic d).obj (op V) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, lineBundlePicardClass_map]
    exact hd
  have he' : (PicF).obj.map (b ≫ a).op (lineBundlePicardClass f M) ∈ (Pic e).obj (op V) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (Pic e).map b.op he
  have h := sub_mem_relativePicardDegreeFppfSubfunctor_obj f hd' he'
  change (PicF).obj.map (b ≫ a).op (lineBundlePicardClass f (L.tensorProduct M)) -
    (PicF).obj.map (b ≫ a).op (lineBundlePicardClass f M) ∈
      (Pic ((d : ℤ) - (e : ℤ))).obj (op V) at h
  rw [lineBundlePicardClass_tensorProduct, map_add, add_sub_cancel_right] at h
  exact h

include π in
omit [π.IsOver (Spec (.of R))] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A Picard section has an affine-fppf-local actual representative of
constant degree near any test point. The open restriction of that affine
test still gives a flat, locally finitely presented neighborhood. -/
theorem exists_fppf_constant_degree_of_picard_section {T : Over S}
    (z : (PicF).obj.obj (op T)) (t : T.left) :
    ∃ (V : Over S) (a : V ⟶ T) (_ : Flat a.left) (_ : LocallyOfFinitePresentation a.left)
      (_ : t ∈ Set.range a.left) (d : ℤ), (PicF).obj.map a.op z ∈ (Pic d).obj (op V) := by
  obtain ⟨A, _, s, p, hp, hp', L, ⟨x, hx⟩, hz⟩ :=
    exists_affine_fppf_picard_representative_over_point f z t
  have : IsAffine (Over.mk s).left := inferInstanceAs (IsAffine (Spec (.of A)))
  obtain ⟨V, a, ha, ⟨y, hy⟩, d, hd⟩ := exists_open_constant_degree_of_affine_lineBundle π L x
  have hflat : Flat (a ≫ p).left := inferInstanceAs (Flat (a.left ≫ p.left))
  have hfp : LocallyOfFinitePresentation (a ≫ p).left :=
    inferInstanceAs (LocallyOfFinitePresentation (a.left ≫ p.left))
  refine ⟨V, a ≫ p, hflat, hfp, ⟨y, ?_⟩, d, ?_⟩
  · change p.left (a.left y) = t
    rw [hy, hx]
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hz]
  exact hd

end LineBundle

section Descent

variable {S X : Scheme.{u}} (f : X ⟶ S)

local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

set_option backward.isDefEq.respectTransparency false in
private theorem degree_eq_of_common_test {V W T : Over S}
    {z : (PicF).obj.obj (op T)} {d e : ℤ} (p : V ⟶ T) (q : W ⟶ T)
    (hd : (PicF).obj.map p.op z ∈ (Pic d).obj (op V))
    (he : (PicF).obj.map q.op z ∈ (Pic e).obj (op W))
    {x : V.left} {y : W.left} (h : p.left x = q.left y) : d = e := by
  obtain ⟨B, l, r, t, hcomp, _, _⟩ := exists_test_over_two_points p q h
  let : Nonempty B.left := ⟨t⟩
  have hl : (PicF).obj.map (l ≫ p).op z ∈ (Pic d).obj (op B) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (Pic d).map l.op hd
  have hr : (PicF).obj.map (r ≫ q).op z ∈ (Pic e).obj (op B) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (Pic e).map r.op he
  rw [hcomp] at hl
  exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj f (T := op B) hl hr

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- An fppf covering on which a Picard section has constant degrees gives an
open description of each degree locus that is valid on all further tests. -/
theorem exists_open_degree_locus_of_fppf_family
    {T : Over S} (z : (PicF).obj.obj (op T)) (d : ℤ)
    {ι : Type u} {V : ι → Over S} (p : ∀ i, V i ⟶ T)
    [∀ i, Flat (p i).left] [∀ i, LocallyOfFinitePresentation (p i).left]
    (hsurj : ∀ t : T.left, ∃ i, t ∈ Set.range (p i).left)
    (e : ι → ℤ)
    (he : ∀ i, (PicF).obj.map (p i).op z ∈ (Pic (e i)).obj (op (V i))) :
    ∃ U : T.left.Opens, ∀ {B : Over S} (g : B ⟶ T),
      (PicF).obj.map g.op z ∈ (Pic d).obj (op B) ↔ Set.range g.left ⊆ (U : Set T.left) := by
  let U₀ : Set T.left := ⋃ i : { i : ι // e i = d }, Set.range (p i.val).left
  let U : T.left.Opens := ⟨U₀, isOpen_iUnion fun i ↦
    (p i.val).left.isOpenMap.isOpen_range⟩
  have hU (i : ι) (x : (V i).left) : (p i).left x ∈ U₀ ↔ e i = d := by
    constructor
    · intro hx
      obtain ⟨j, y, hy⟩ := Set.mem_iUnion.mp hx
      exact (degree_eq_of_common_test f (p i) (p j.val) (he i) (he j.val) hy.symm).trans j.property
    · intro hi
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, x, rfl⟩
  have hcover : Sieve.ofArrows V p ∈ (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    exact (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr
      ⟨hsurj, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  refine ⟨U, fun {B} g ↦ ?_⟩
  constructor
  · rintro hg _ ⟨b, rfl⟩
    obtain ⟨i, x, hx⟩ := hsurj (g.left b)
    have hi : e i = d := degree_eq_of_common_test f (p i) g (he i) hg hx
    change g.left b ∈ U₀
    rw [← hx]
    exact (hU i x).mpr hi
  · intro hg
    apply (Subfunctor.isSheaf_iff _ ((PicF).isSheaf_obj_comp (forget AddCommGrpCat))).mp
      (isSheaf_relativePicardDegreeFppfSubfunctor f d) (op B)
    apply (Scheme.fppfTopology.over S).superset_covering ?_
      ((Scheme.fppfTopology.over S).pullback_stable g hcover)
    intro A a ha
    obtain ⟨i, r, hr⟩ := Sieve.ofArrows.exists ha
    change (PicF).obj.map a.op ((PicF).obj.map g.op z) ∈ (Pic d).obj (op A)
    have hmem : (PicF).obj.map a.op ((PicF).obj.map g.op z) ∈ (Pic (e i)).obj (op A) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hr,
        op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact (Pic (e i)).map r.op (he i)
    intro K _ _ ξ
    have hdi : e i = d := by
      let x : A.left := ξ (IsLocalRing.closedPoint K)
      apply (hU i (r.left x)).mp
      have hx : (p i).left (r.left x) = g.left (a.left x) :=
        congrArg (fun m : A ⟶ T ↦ m.left x) hr.symm
      rw [hx]
      exact hg ⟨a.left x, rfl⟩
    exact (hmem K ξ).trans hdi

end Descent

section DegreeLocus

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

include π in
omit [π.IsOver (Spec (.of R))] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Degree membership of any relative Picard section is represented by an
open subscheme of its test, with no Noetherian condition on that test. -/
theorem exists_open_degree_locus_of_finite_to_projectiveLine {T : Over S}
    (z : (PicF).obj.obj (op T)) (d : ℤ) :
    ∃ U : T.left.Opens, ∀ {B : Over S} (g : B ⟶ T),
      (PicF).obj.map g.op z ∈ (Pic d).obj (op B) ↔ Set.range g.left ⊆ (U : Set T.left) := by
  have hlocal (t : T.left) := exists_fppf_constant_degree_of_picard_section π z t
  choose V p hp hp' hx e he using hlocal
  let : ∀ t, Flat (p t).left := hp
  let : ∀ t, LocallyOfFinitePresentation (p t).left := hp'
  exact exists_open_degree_locus_of_fppf_family f z d p (fun t ↦ ⟨t, hx t⟩) e he

end DegreeLocus

#print axioms exists_open_constant_degree_of_affine_lineBundle
#print axioms exists_fppf_constant_degree_of_picard_section
#print axioms exists_open_degree_locus_of_fppf_family
#print axioms exists_open_degree_locus_of_finite_to_projectiveLine

end
end GonalityDensity
