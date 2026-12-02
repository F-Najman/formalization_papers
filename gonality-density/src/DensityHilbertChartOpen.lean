import DensityHilbertBasisLocus
import DensityHilbertZariskiDescent
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Natural affine charts in the Hilbert functor

The universal polynomial quotient defines a natural chart on all test
schemes. Its injectivity and restriction to affine tests are checked here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MvPolynomial Stacks.Hilbert.ChartAlgebra
open TauCeti.AlgebraicGeometry

namespace GonalityDensity
namespace AffineHilbertComparison

noncomputable section

universe u

variable {R σ : Type u} [CommRing R] {d : ℕ}

local notation "Test" => Over (Spec (CommRingCat.of R))
local notation "F" => Subfunctor.toFunctor (finiteFlatHilbertSubfunctor (affineSpaceMap σ R) d)

/-- The morphisms of affine tests are exactly the coefficient homomorphisms. -/
def affineTestHomEquiv {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    (affineTest R B ⟶ affineTest R A) ≃ (A →ₐ[R] B) where
  toFun g := Spec.homEquivAlgHom ⟨g.left, Over.w g⟩
  invFun := affineTestMap
  left_inv g := by
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨g.left, Over.w g⟩)
  right_inv ψ := by
    have h : (⟨(affineTestMap ψ).left, Over.w (affineTestMap ψ)⟩ :
        {f : Spec (.of B) ⟶ Spec (.of A) //
          f ≫ Spec.algebraMap R A = Spec.algebraMap R B}) = Spec.homEquivAlgHom.symm ψ := by
      apply Subtype.ext
      exact (Spec.homEquivAlgHom_symm_apply_val ψ).symm
    change Spec.homEquivAlgHom ⟨(affineTestMap ψ).left, Over.w (affineTestMap ψ)⟩ = ψ
    rw [h, Equiv.apply_symm_apply]

/-- The affine chart scheme with the universal quotient. -/
abbrev hilbertAffineChartScheme (W : Fin d → MvPolynomial σ R) : Test :=
  affineTest R (Univ W)

variable (W : Fin d → MvPolynomial σ R)

/-- The universal chart quotient defines a map to the actual Hilbert functor
on the entire category of test schemes. -/
def hilbertAffineChartMap : yoneda.obj (hilbertAffineChartScheme W) ⟶ F :=
  yonedaEquiv.symm (actualAffineHilbertChartPoint σ W (AlgHom.id R (Univ W)))

@[simp]
theorem hilbertAffineChartMap_affine {B : Type u} [CommRing B] [Algebra R B]
    (ψ : Univ W →ₐ[R] B) :
    (hilbertAffineChartMap W).app (op (affineTest R B)) (affineTestMap ψ) =
      actualAffineHilbertChartPoint σ W ψ := by
  change (F).map (affineTestMap ψ).op
    (actualAffineHilbertChartPoint σ W (AlgHom.id R (Univ W))) = _
  rw [actualAffineHilbertChartPoint_naturality]
  simp

private theorem actualAffineHilbertChartPoint_injective {B : Type u} [CommRing B] [Algebra R B] :
    Function.Injective (actualAffineHilbertChartPoint σ (B := B) W) := by
  intro ψ ψ' h
  apply (affineHilbertChartEquivAlgHom W).symm.injective
  apply (actualAffineHilbertChartEquiv σ W).injective
  exact Subtype.ext h

/-- On affine tests, the natural chart morphism is injective. -/
theorem hilbertAffineChartMap_injective_affine {B : Type u} [CommRing B] [Algebra R B] :
    Function.Injective ((hilbertAffineChartMap W).app (op (affineTest R B))) := by
  intro g h hh
  obtain ⟨ψ, rfl⟩ := (affineTestHomEquiv (R := R)).symm.surjective g
  obtain ⟨ψ', rfl⟩ := (affineTestHomEquiv (R := R)).symm.surjective h
  change (hilbertAffineChartMap W).app (op (affineTest R B)) (affineTestMap ψ) =
    (hilbertAffineChartMap W).app (op (affineTest R B)) (affineTestMap ψ') at hh
  rw [hilbertAffineChartMap_affine, hilbertAffineChartMap_affine] at hh
  exact congrArg affineTestMap (actualAffineHilbertChartPoint_injective W hh)

private abbrev affineOpenTest (T : Test) (U : T.left.affineOpens) : Test :=
  letI := T.hom.sectionsAlgebra U.val
  affineTest R Γ(T.left, U.val)

private def affineOpenTestIncl (T : Test) (U : T.left.affineOpens) : affineOpenTest T U ⟶ T :=
  Over.homMk U.property.fromSpec (by
    let := T.hom.sectionsAlgebra U.val
    exact T.hom.fromSpec_toSpec U.property)

private def spectrumOpenCover (T : Test) : T.left.OpenCover :=
  Scheme.Cover.mkOfCovers T.left.affineOpens (fun U ↦ (affineOpenTest T U).left)
    (fun U ↦ (affineOpenTestIncl T U).left) (by
      intro x
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
        ((iSup_affineOpens_eq_top T.left).ge (Set.mem_univ x))
      have : x ∈ Set.range U.property.fromSpec := by rwa [U.property.range_fromSpec]
      obtain ⟨y, hy⟩ := this
      exact ⟨U, y, hy⟩) (fun U ↦ U.property.isOpenImmersion_fromSpec)

/-- The Hilbert chart map is injective on arbitrary test schemes. -/
theorem hilbertAffineChartMap_injective (T : Test) :
    Function.Injective ((hilbertAffineChartMap W).app (op T)) := by
  intro a b h
  apply Over.OverMorphism.ext
  apply (spectrumOpenCover T).hom_ext
  intro U
  let i := affineOpenTestIncl T U
  have h' := congrArg ((F).map i.op) h
  rw [← NatTrans.naturality_apply (hilbertAffineChartMap W) i.op,
    ← NatTrans.naturality_apply (hilbertAffineChartMap W) i.op] at h'
  change (hilbertAffineChartMap W).app (op (affineOpenTest T U)) (i ≫ a) =
    (hilbertAffineChartMap W).app (op (affineOpenTest T U)) (i ≫ b) at h'
  let := T.hom.sectionsAlgebra U.val
  have e := hilbertAffineChartMap_injective_affine W (B := Γ(T.left, U.val)) h'
  exact congrArg CommaMorphism.left e

private theorem hilbertAffineChartMap_comp {U T : Test} (a : U ⟶ T)
    (b : T ⟶ hilbertAffineChartScheme W) :
    (hilbertAffineChartMap W).app (op U) (a ≫ b) =
      (F).map a.op ((hilbertAffineChartMap W).app (op T) b) := by
  change (F).map (a ≫ b).op (actualAffineHilbertChartPoint σ W (AlgHom.id R (Univ W))) =
    (F).map a.op ((F).map b.op (actualAffineHilbertChartPoint σ W (AlgHom.id R (Univ W))))
  rw [op_comp, Functor.map_comp_apply]

/-- The image of an affine Hilbert chart is local on the test scheme. -/
theorem exists_hilbertAffineChartLift_of_zariskiCover {T : Test} {ι : Type*} {V : ι → Test}
    (a : ∀ i, V i ⟶ T)
    (ha : Sieve.ofArrows (fun i ↦ (V i).left) (fun i ↦ (a i).left) ∈
      Scheme.zariskiTopology T.left)
    (Z : (F).obj (op T))
    (hZ : ∀ i, ∃ b : V i ⟶ hilbertAffineChartScheme W,
      (hilbertAffineChartMap W).app (op (V i)) b = (F).map (a i).op Z) :
    ∃ b : T ⟶ hilbertAffineChartScheme W, (hilbertAffineChartMap W).app (op T) b = Z := by
  classical
  choose b hb using hZ
  have hYoneda : Presieve.IsSheaf ((Scheme.zariskiTopology.over (Spec (.of R))))
      (yoneda.obj (hilbertAffineChartScheme W)) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hcompat : Presieve.Arrows.Compatible (yoneda.obj (hilbertAffineChartScheme W)) a b := by
    intro i j U g h e
    change g ≫ b i = h ≫ b j
    apply hilbertAffineChartMap_injective W U
    rw [hilbertAffineChartMap_comp, hilbertAffineChartMap_comp, hb i, hb j,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]
  have hglue := (Presieve.isSheafFor_arrows_iff _ _).mp (hYoneda.isSheafFor_ofArrows_over a ha) b hcompat
  obtain ⟨c, hc, _⟩ := hglue
  refine ⟨c, ?_⟩
  have hF : Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (.of R))) F :=
    finiteFlatHilbert_isSheaf_zariski
  have hS := (Presieve.isSheafFor_arrows_iff _ _).mp (hF.isSheafFor_ofArrows_over a ha)
  let x := Presieve.Arrows.toCompatible F a Z
  have hr := hS x.val x.property
  refine hr.unique ?_ (fun i ↦ rfl)
  intro i
  change (F).map (a i).op ((hilbertAffineChartMap W).app (op T) c) = (F).map (a i).op Z
  rw [← hilbertAffineChartMap_comp]
  have hci : a i ≫ c = b i := hc i
  rw [hci, hb i]

/-- For arbitrary morphisms between affine tests, the locus criterion for the
natural chart map is exactly the previously constructed open condition. -/
theorem hilbertAffineChartLift_affine_iff {B C : Type u} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (g : affineTest R C ⟶ affineTest R B)
    (Z : (F).obj (op (affineTest R B))) :
    (∃ a : affineTest R C ⟶ hilbertAffineChartScheme W,
      (hilbertAffineChartMap W).app (op (affineTest R C)) a = (F).map g.op Z) ↔
    Set.range g.left ⊆ (hilbertChartLocusOpen Z W : Set (Spec (.of B))) := by
  obtain ⟨ψ, rfl⟩ := (affineTestHomEquiv (R := R)).symm.surjective g
  change (∃ a : affineTest R C ⟶ hilbertAffineChartScheme W,
      (hilbertAffineChartMap W).app (op (affineTest R C)) a = (F).map (affineTestMap ψ).op Z) ↔ _
  let : Algebra B C := ψ.toRingHom.toAlgebra
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have hψ : IsScalarTower.toAlgHom R B C = ψ := AlgHom.ext fun _ ↦ rfl
  have h := hilbertChartLocusOpen_iff (C := C) Z W
  rw [hψ] at h
  let U := hilbertChartLocusOpen Z W
  let i : Spec (.of C) ⟶ Spec (.of B) := (affineTestMap ψ).left
  have hU : Set.range U.ι = (U : Set (Spec (.of B))) := by simp
  have hRange : (∃! l : Spec (.of C) ⟶ U.toScheme, l ≫ U.ι = i) ↔
      Set.range i ⊆ (U : Set (Spec (.of B))) := by
    rw [← hU]
    constructor
    · rintro ⟨l, hl, -⟩
      rw [← hl]
      rintro _ ⟨x, rfl⟩
      exact ⟨l x, rfl⟩
    · intro hr
      exact ⟨IsOpenImmersion.lift U.ι i hr, IsOpenImmersion.lift_fac U.ι i hr,
        fun l hl ↦ IsOpenImmersion.lift_uniq U.ι i hr l hl⟩
  refine Iff.trans ?_ (h.trans hRange)
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨α, rfl⟩ := (affineTestHomEquiv (R := R)).symm.surjective a
    exact ⟨α, (hilbertAffineChartMap_affine W α).symm.trans ha⟩
  · rintro ⟨α, ha⟩
    exact ⟨affineTestMap α, (hilbertAffineChartMap_affine W α).trans ha⟩

private abbrev openTest (T : Test) (U : T.left.Opens) : Test := Over.mk (U.ι ≫ T.hom)

private abbrev openTestIncl (T : Test) (U : T.left.Opens) : openTest T U ⟶ T :=
  Over.homMk U.ι

private theorem spectrumOpenCover_sieve (T : Test) :
    Sieve.ofArrows (fun U ↦ (affineOpenTest T U).left) (fun U ↦ (affineOpenTestIncl T U).left) ∈
      Scheme.zariskiTopology T.left :=
  (spectrumOpenCover T).mem_grothendieckTopology

/-- The calculated open locus of an affine test carries a chart lift over its
whole open subscheme, by gluing the affine lifts. -/
theorem exists_hilbertAffineChartLift_on_affineLocus {B : Type u} [CommRing B] [Algebra R B]
    (Z : (F).obj (op (affineTest R B))) :
    let U := hilbertChartLocusOpen Z W
    ∃ a : openTest (affineTest R B) U ⟶ hilbertAffineChartScheme W,
      (hilbertAffineChartMap W).app (op (openTest (affineTest R B) U)) a =
        (F).map (openTestIncl (affineTest R B) U).op Z := by
  let U := hilbertChartLocusOpen Z W
  let T := openTest (affineTest R B) U
  let j := openTestIncl (affineTest R B) U
  apply exists_hilbertAffineChartLift_of_zariskiCover W (affineOpenTestIncl T) (spectrumOpenCover_sieve T)
  intro V
  let i := affineOpenTestIncl T V
  let := T.hom.sectionsAlgebra V.val
  have hRange : Set.range (i ≫ j).left ⊆ (U : Set (Spec (.of B))) := by
    rintro _ ⟨x, rfl⟩
    exact (i.left x).property
  obtain ⟨a, ha⟩ := (hilbertAffineChartLift_affine_iff W (i ≫ j) Z).mpr hRange
  exact ⟨a, ha.trans (by rw [op_comp, Functor.map_comp_apply])⟩

private def openHasChartLift {T : Test} (Z : (F).obj (op T)) (U : T.left.Opens) : Prop :=
  ∃ a : openTest T U ⟶ hilbertAffineChartScheme W,
    (hilbertAffineChartMap W).app (op (openTest T U)) a = (F).map (openTestIncl T U).op Z

/-- The locus of the Hilbert chart on an arbitrary test scheme. -/
def hilbertChartOpen {T : Test} (Z : (F).obj (op T)) : T.left.Opens :=
  ⨆ U : {U : T.left.Opens // openHasChartLift W Z U}, U.val

private theorem openHasChartLift_opensRange {T V : Test} (i : V ⟶ T)
    [IsOpenImmersion i.left] (Z : (F).obj (op T))
    (a : V ⟶ hilbertAffineChartScheme W)
    (ha : (hilbertAffineChartMap W).app (op V) a = (F).map i.op Z) :
    openHasChartLift W Z i.left.opensRange := by
  let e := i.left.isoOpensRange
  let j : openTest T i.left.opensRange ⟶ V := Over.homMk e.inv (by
    rw [← Over.w i, ← Category.assoc]
    exact congrArg (· ≫ T.hom) i.left.isoOpensRange_inv_comp)
  have hj : j ≫ i = openTestIncl T i.left.opensRange :=
    Over.OverMorphism.ext i.left.isoOpensRange_inv_comp
  refine ⟨j ≫ a, ?_⟩
  rw [hilbertAffineChartMap_comp, ha, ← Functor.map_comp_apply, ← op_comp, hj]

private theorem exists_hilbertAffineChartLift_of_range {T V : Test} (g : V ⟶ T)
    (Z : (F).obj (op T)) (hg : Set.range g.left ⊆ (hilbertChartOpen W Z : Set T.left)) :
    ∃ a : V ⟶ hilbertAffineChartScheme W,
      (hilbertAffineChartMap W).app (op V) a = (F).map g.op Z := by
  let I := {U : T.left.Opens // openHasChartLift W Z U}
  let VU (U : I) : V.left.Opens := g.left ⁻¹ᵁ U.val
  have hcover : ⨆ U : I, VU U = ⊤ := by
    ext x
    constructor
    · intro _
      exact TopologicalSpace.Opens.mem_top x
    · intro _
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp (hg (Set.mem_range_self x))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, hU⟩
  let 𝒰 := V.left.openCoverOfIsOpenCover VU hcover
  have h𝒰 : Sieve.ofArrows (fun U ↦ (openTest V (VU U)).left)
      (fun U ↦ (openTestIncl V (VU U)).left) ∈ Scheme.zariskiTopology V.left :=
    𝒰.mem_grothendieckTopology
  apply exists_hilbertAffineChartLift_of_zariskiCover W (fun U ↦ openTestIncl V (VU U)) h𝒰
  intro U
  let i := openTestIncl V (VU U)
  let j := openTestIncl T U.val
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.val.ι)
  have hr : Set.range (i ≫ g).left ⊆ Set.range j.left := by
    rw [show j.left = U.val.ι from rfl, Scheme.Opens.range_ι]
    rintro y ⟨v, rfl⟩
    exact v.property
  let u := IsOpenImmersion.lift j.left (i ≫ g).left hr
  have hu : u ≫ j.left = (i ≫ g).left := IsOpenImmersion.lift_fac _ _ _
  let k : openTest V (VU U) ⟶ openTest T U.val := Over.homMk u (by
    change u ≫ (j.left ≫ T.hom) = _
    rw [← Category.assoc, hu, Over.w])
  have hk : k ≫ j = i ≫ g := Over.OverMorphism.ext hu
  obtain ⟨a, ha⟩ := U.property
  exact ⟨k ≫ a, by
    rw [hilbertAffineChartMap_comp, ha, ← Functor.map_comp_apply, ← op_comp, hk,
      op_comp, Functor.map_comp_apply]⟩

private theorem range_subset_hilbertChartOpen_of_lift {T V : Test} (g : V ⟶ T)
    (Z : (F).obj (op T)) (a : V ⟶ hilbertAffineChartScheme W)
    (ha : (hilbertAffineChartMap W).app (op V) a = (F).map g.op Z) :
    Set.range g.left ⊆ (hilbertChartOpen W Z : Set T.left) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top T.left).ge (Set.mem_univ (g.left y)))
  change g.left y ∈ U.val at hU
  obtain ⟨N, hNaff, hNy, hNU⟩ := exists_isAffineOpen_mem_and_subset
    (x := y) (U := g.left ⁻¹ᵁ U.val) hU
  let N' : V.left.affineOpens := ⟨N, hNaff⟩
  let := T.hom.sectionsAlgebra U.val
  let := V.hom.sectionsAlgebra N
  let i := affineOpenTestIncl T U
  let j := affineOpenTestIncl V N'
  have hi : IsOpenImmersion i.left := U.property.isOpenImmersion_fromSpec
  have hr : Set.range (j ≫ g).left ⊆ Set.range i.left := by
    rw [show i.left = U.property.fromSpec from rfl, U.property.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    apply hNU
    change hNaff.fromSpec z ∈ N
    exact hNaff.range_fromSpec.le (Set.mem_range_self z)
  let b := IsOpenImmersion.lift i.left (j ≫ g).left hr
  have hb : b ≫ i.left = (j ≫ g).left := IsOpenImmersion.lift_fac _ _ _
  let k : affineOpenTest V N' ⟶ affineOpenTest T U := Over.homMk b (by
    rw [← Over.w i, ← Category.assoc, hb, Over.w])
  have hk : k ≫ i = j ≫ g := Over.OverMorphism.ext hb
  let ZU := (F).map i.op Z
  have hz : (hilbertAffineChartMap W).app (op (affineOpenTest V N')) (j ≫ a) =
      (F).map k.op ZU := by
    rw [hilbertAffineChartMap_comp, ha, ← Functor.map_comp_apply, ← op_comp, ← hk,
      op_comp, Functor.map_comp_apply]
  let G : (affineOpenTest T U).left.Opens := hilbertChartLocusOpen ZU W
  have hG : Set.range k.left ⊆ (G : Set (affineOpenTest T U).left) :=
    (hilbertAffineChartLift_affine_iff W k ZU).mp ⟨_, hz⟩
  obtain ⟨c, hc⟩ := exists_hilbertAffineChartLift_on_affineLocus W ZU
  let t : openTest (affineOpenTest T U) G ⟶ T := openTestIncl (affineOpenTest T U) G ≫ i
  have : IsOpenImmersion t.left := by
    change IsOpenImmersion (G.ι ≫ i.left)
    infer_instance
  have hg : openHasChartLift W Z t.left.opensRange := by
    apply openHasChartLift_opensRange W t Z c
    exact hc.trans (by rw [op_comp, Functor.map_comp_apply])
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨⟨t.left.opensRange, hg⟩, ?_⟩
  change g.left y ∈ Set.range t.left
  have hy : y ∈ Set.range j.left := by
    rw [show j.left = hNaff.fromSpec from rfl, hNaff.range_fromSpec]
    exact hNy
  obtain ⟨z, rfl⟩ := hy
  refine ⟨⟨k.left z, hG (Set.mem_range_self z)⟩, ?_⟩
  exact congrArg (fun h : affineOpenTest V N' ⟶ T ↦ h.left z) hk

/-- Pulling a natural Hilbert chart back along any test family is represented
by the open immersion of the chart locus, on arbitrary test schemes. -/
theorem hilbertChartLift_iff_openRange {T V : Test} (g : V ⟶ T) (Z : (F).obj (op T)) :
    (∃ a : V ⟶ hilbertAffineChartScheme W,
      (hilbertAffineChartMap W).app (op V) a = (F).map g.op Z) ↔
    Set.range g.left ⊆ (hilbertChartOpen W Z : Set T.left) :=
  ⟨fun ⟨a, ha⟩ ↦ range_subset_hilbertChartOpen_of_lift W g Z a ha,
    exists_hilbertAffineChartLift_of_range W g Z⟩

/-- The chart with the base structure map recorded as part of each Hilbert point. -/
def hilbertAffineChartMapAbsolute :
    yoneda.obj (hilbertAffineChartScheme W).left ⟶ Over.sigmaPresheaf F :=
  yonedaEquiv.symm ⟨(hilbertAffineChartScheme W).hom,
    actualAffineHilbertChartPoint σ W (AlgHom.id R (Univ W))⟩

private theorem hilbertAffineChartMapAbsolute_apply {T : Test} (a : T ⟶ hilbertAffineChartScheme W) :
    (hilbertAffineChartMapAbsolute W).app (op T.left) a.left =
      ⟨T.hom, (hilbertAffineChartMap W).app (op T) a⟩ := by
  exact Over.sigmaPresheaf_map_left_mk a _

/-- The absolute Hilbert chart map is a representable open immersion. -/
theorem hilbertAffineChartMap_isOpenImmersion :
    IsOpenImmersion.presheaf (hilbertAffineChartMapAbsolute W) := by
  apply MorphismProperty.relative.of_exists
  intro Y η
  obtain ⟨z, rfl⟩ := yonedaEquiv.symm.surjective η
  change Σ k : Y ⟶ Spec (.of R), (F).obj (op (Over.mk k)) at z
  obtain ⟨s, Z⟩ := z
  let T : Test := Over.mk s
  let U := hilbertChartOpen W (T := T) Z
  let j := openTestIncl T U
  obtain ⟨a, ha⟩ := (hilbertChartLift_iff_openRange W j Z).mpr (by
    change Set.range U.ι ⊆ (U : Set T.left)
    rw [Scheme.Opens.range_ι])
  refine ⟨U.toScheme, yoneda.map a.left, U.ι, ?_, inferInstance⟩
  rw [IsPullback.iff_app]
  intro V
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro ℓ
    let V₀ : Test := Over.mk (ℓ ≫ (openTest T U).hom)
    let ℓ' : V₀ ⟶ openTest T U := Over.homMk ℓ
    change (hilbertAffineChartMapAbsolute W).app (op V₀.left) (ℓ' ≫ a).left =
      (Over.sigmaPresheaf F).map (ℓ' ≫ j).left.op ⟨T.hom, Z⟩
    rw [hilbertAffineChartMapAbsolute_apply, Over.sigmaPresheaf_map_left_mk,
      hilbertAffineChartMap_comp, ha, ← Functor.map_comp_apply, ← op_comp]
  · intro a b h
    exact (cancel_mono U.ι).mp h.2
  · intro b g h
    change V.unop ⟶ Y at g
    change (hilbertAffineChartMapAbsolute W).app (op V.unop) b =
      (Over.sigmaPresheaf F).map g.op ⟨T.hom, Z⟩ at h
    have hbase : b ≫ (hilbertAffineChartScheme W).hom = g ≫ T.hom := congrArg Sigma.fst h
    let V₀ : Test := Over.mk (g ≫ T.hom)
    let b' : V₀ ⟶ hilbertAffineChartScheme W := Over.homMk b hbase
    let g' : V₀ ⟶ T := Over.homMk g
    change (hilbertAffineChartMapAbsolute W).app (op V₀.left) b'.left =
      (Over.sigmaPresheaf F).map g'.left.op ⟨T.hom, Z⟩ at h
    rw [hilbertAffineChartMapAbsolute_apply, Over.sigmaPresheaf_map_left_mk] at h
    have hb : (hilbertAffineChartMap W).app (op V₀) b' = (F).map g'.op Z :=
      eq_of_heq (Sigma.mk.inj h).2
    have hg := (hilbertChartLift_iff_openRange W g' Z).mp ⟨b', hb⟩
    have hg' : Set.range g'.left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      exact hg
    let l := IsOpenImmersion.lift U.ι g'.left hg'
    have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
    let l' : V₀ ⟶ openTest T U := Over.homMk l (by
      change l ≫ (U.ι ≫ T.hom) = _
      rw [← Category.assoc, hl]
      rfl)
    have hl' : l' ≫ j = g' := Over.OverMorphism.ext hl
    refine ⟨l, ?_, hl⟩
    have hh : l' ≫ a = b' := by
      apply hilbertAffineChartMap_injective W V₀
      rw [hilbertAffineChartMap_comp, ha, hb, ← Functor.map_comp_apply, ← op_comp, hl']
    exact congrArg CommaMorphism.left hh

/-- For any test family, the loci of the affine Hilbert charts cover the test scheme. -/
theorem iSup_hilbertChartOpen_eq_top (T : Test) (Z : (F).obj (op T)) :
    ⨆ W : Fin d → MvPolynomial σ R, hilbertChartOpen W Z = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top T.left).ge (Set.mem_univ x))
  let i := affineOpenTestIncl T U
  have hx : x ∈ Set.range i.left := by
    rw [show i.left = U.property.fromSpec from rfl, U.property.range_fromSpec]
    exact hU
  obtain ⟨y, rfl⟩ := hx
  let B := Γ(T.left, U.val)
  let := T.hom.sectionsAlgebra U.val
  let ZU := (F).map i.op Z
  obtain ⟨r, hr, m, ψ, hψ⟩ := exists_actualAffineHilbertChart_on_standardOpen ZU
    (show PrimeSpectrum B from y)
  let W : Fin d → MvPolynomial σ R := fun j ↦ monomial (m j) 1
  let g := affineTestMap (IsScalarTower.toAlgHom R B (Localization.Away r))
  have hgy : y ∈ Set.range g.left := by
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hr
  have hZ : (hilbertAffineChartMap W).app (op (affineTest R (Localization.Away r)))
      (affineTestMap ψ) = (F).map (g ≫ i).op Z := by
    rw [hilbertAffineChartMap_affine, op_comp, Functor.map_comp_apply]
    exact hψ
  have hg := (hilbertChartLift_iff_openRange W (g ≫ i) Z).mp ⟨_, hZ⟩
  obtain ⟨y', hy⟩ := hgy
  apply TopologicalSpace.Opens.mem_iSup.mpr
  exact ⟨W, hg ⟨y', congrArg (fun t ↦ i.left t) hy⟩⟩

/-- The coproduct of the chart maps is locally surjective for the Zariski topology. -/
instance hilbertAffineCharts_isLocallySurjective :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc (fun W : Fin d → MvPolynomial σ R ↦ hilbertAffineChartMapAbsolute W)) where
  imageSieve_mem {U} z := by
    change Σ s : U ⟶ Spec (.of R), (F).obj (op (Over.mk s)) at z
    obtain ⟨s, Z⟩ := z
    let T : Test := Over.mk s
    let opens (W : Fin d → MvPolynomial σ R) := hilbertChartOpen W (T := T) Z
    let 𝒰 := U.openCoverOfIsOpenCover opens (iSup_hilbertChartOpen_eq_top T Z)
    apply Scheme.mem_grothendieckTopology_iff.mpr
    refine ⟨𝒰, ?_⟩
    rintro V _ ⟨idx⟩
    let W : Fin d → MvPolynomial σ R := idx
    let j := openTestIncl T (opens W)
    obtain ⟨a, ha⟩ := (hilbertChartLift_iff_openRange W j Z).mpr (by
      change Set.range (opens W).ι ⊆ (opens W : Set T.left)
      rw [Scheme.Opens.range_ι])
    let V := (openTest T (opens W)).left
    refine ⟨(Sigma.ι (fun W : Fin d → MvPolynomial σ R ↦ yoneda.obj (hilbertAffineChartScheme W).left)
      W).app (op V) a.left, ?_⟩
    change (Sigma.desc (fun W : Fin d → MvPolynomial σ R ↦ hilbertAffineChartMapAbsolute W)).app (op V)
      _ = (Over.sigmaPresheaf F).map j.left.op ⟨T.hom, Z⟩
    rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc, hilbertAffineChartMapAbsolute_apply,
      Over.sigmaPresheaf_map_left_mk, ha]

private theorem sigmaRepresentable_homEquiv_left {S Y : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ Type u}
    (r : (Over.sigmaPresheaf G).RepresentableBy Y) {T : Over S}
    (g : T ⟶ Over.mk (r.homEquiv (𝟙 Y)).1) :
    r.homEquiv g.left = ⟨T.hom, G.map g.op (r.homEquiv (𝟙 Y)).2⟩ := by
  rw [r.homEquiv_eq]
  exact Over.sigmaPresheaf_map_left_mk g _

/-- A scheme representing the absolute presheaf of pairs of a structure map and a
family represents the relative functor over the base of its universal family. -/
def representableByOverOfSigma {S Y : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ Type u}
    (r : (Over.sigmaPresheaf G).RepresentableBy Y) :
    G.RepresentableBy (Over.mk (r.homEquiv (𝟙 Y)).1) where
  homEquiv {T} := Equiv.ofBijective (fun g ↦ G.map g.op (r.homEquiv (𝟙 Y)).2) (by
    constructor
    · intro a b h
      apply Over.OverMorphism.ext
      apply r.homEquiv.injective
      change G.map a.op (r.homEquiv (𝟙 Y)).2 = G.map b.op (r.homEquiv (𝟙 Y)).2 at h
      rw [sigmaRepresentable_homEquiv_left, sigmaRepresentable_homEquiv_left]
      exact congrArg (Sigma.mk T.hom) h
    · intro Z
      let y : (Over.sigmaPresheaf G).obj (op T.left) := ⟨T.hom, Z⟩
      let a := r.homEquiv.symm y
      have ha : r.homEquiv a = y := r.homEquiv.apply_symm_apply y
      have hbase : a ≫ (r.homEquiv (𝟙 Y)).1 = T.hom :=
        congrArg Sigma.fst ((r.homEquiv_eq a).symm.trans ha)
      let b : T ⟶ Over.mk (r.homEquiv (𝟙 Y)).1 := Over.homMk a hbase
      have hpair := (sigmaRepresentable_homEquiv_left r b).symm.trans ha
      exact ⟨b, eq_of_heq (Sigma.mk.inj hpair).2⟩)
  homEquiv_comp g h := by
    change G.map (g ≫ h).op _ = G.map g.op (G.map h.op _)
    rw [op_comp, Functor.map_comp_apply]

/-- Finite flat closed subschemes of rank `d` in affine space are represented
by the Hilbert scheme obtained by gluing the checked polynomial charts. -/
theorem isRepresentable_hilbertAffineSpace : (F).IsRepresentable := by
  let G := Over.sigmaPresheaf (F)
  have hG : Presieve.IsSheaf Scheme.zariskiTopology G :=
    (Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)).mp finiteFlatHilbert_isSheaf_zariski
  let F' : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨G, (isSheaf_iff_isSheaf_of_type _ _).mpr hG⟩
  have hrep : G.IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable («F» := F')
      (f := fun W : Fin d → MvPolynomial σ R ↦ hilbertAffineChartMapAbsolute W)
      (fun W ↦ hilbertAffineChartMap_isOpenImmersion W)
  obtain ⟨X, ⟨r⟩⟩ := hrep
  exact (representableByOverOfSigma r).isRepresentable

#print axioms hilbertAffineChartMap_affine
#print axioms hilbertAffineChartMap_injective
#print axioms exists_hilbertAffineChartLift_of_zariskiCover
#print axioms hilbertAffineChartLift_affine_iff
#print axioms exists_hilbertAffineChartLift_on_affineLocus
#print axioms hilbertChartLift_iff_openRange
#print axioms hilbertAffineChartMap_isOpenImmersion
#print axioms iSup_hilbertChartOpen_eq_top
#print axioms hilbertAffineCharts_isLocallySurjective
#print axioms isRepresentable_hilbertAffineSpace

end

end AffineHilbertComparison
end GonalityDensity
