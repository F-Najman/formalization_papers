/-
The canonical comparison proof adapts
`TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange`.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the Tau Ceti LICENSE file.
-/
import DensityPicardEvaluationClass
import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.Flat.Reduced.Basic

/-! # Canonical Abel evaluation over reduced bases -/

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open Scheme Module

namespace GonalityDensity

universe u

noncomputable section

private theorem lTensor_left_exact_of_flat_cokernel {R : Type*} [CommRing R]
    (A : Type*) [CommRing A] [Algebra R A]
    {E F G : Type*} [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    {a : E →ₗ[R] F} {d : F →ₗ[R] G} [Module.Flat R G]
    [Module.Flat R (G ⧸ LinearMap.range d)] (h : Function.Exact a d)
    (ha : Function.Injective a) :
    Function.Exact (a.lTensor A) (d.lTensor A) ∧ Function.Injective (a.lTensor A) := by
  have : Module.Flat R (LinearMap.range d) := (LinearMap.range d).flat_of_flat_quotient
  have h' : Function.Exact a d.rangeRestrict := by
    intro x
    exact (Subtype.ext_iff.trans (h x))
  have hinj : Function.Injective ((LinearMap.range d).subtype.lTensor A) :=
    LinearMap.lTensor_injective_of_exact_of_flat _ (LinearMap.range d).mkQ_surjective _
      (LinearMap.range d).injective_subtype (LinearMap.exact_subtype_mkQ _) A
  have hcomp : (LinearMap.range d).subtype.lTensor A ∘ₗ d.rangeRestrict.lTensor A =
      d.lTensor A := by rw [← LinearMap.lTensor_comp, LinearMap.subtype_comp_rangeRestrict]
  refine ⟨?_, LinearMap.lTensor_injective_of_exact_of_flat _
    d.surjective_rangeRestrict _ ha h' A⟩
  intro x
  rw [← hcomp, LinearMap.comp_apply, ← map_zero ((LinearMap.range d).subtype.lTensor A),
    hinj.eq_iff]
  exact lTensor_exact A h' d.surjective_rangeRestrict x

section CanonicalBaseChange

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

include H in
set_option maxHeartbeats 600000 in
/-- On a two-affine cover with affine intersection, flat first cohomology and
flat overlap coefficients imply that the canonical map on global sections
commutes with arbitrary affine base change. -/
theorem bijective_cohomologyBaseChange_zero_of_flat_cohomology_one (M : X.Modules)
    [M.IsQuasicoherent] {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Module.Flat R (Cohomology M 1)] :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  -- The actions of `R` on sections over `X`, and of `R'` and `R` on sections over `Y`.
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, W) Γ(M, W) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 0
  have := isScalarTower_cohomology R X M 1
  let : ∀ W' : Y.Opens, Algebra R' Γ(Y, W') := fun W' ↦
    ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
  let : ∀ W' : Y.Opens, Module R' Γ((Scheme.Modules.pullback g).obj M, W') := fun W' ↦
    sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) W'
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, W') Γ((Scheme.Modules.pullback g).obj M, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, ⊤) Γ((Scheme.Modules.pullback g).obj M, W') :=
    isScalarTower_sections R' ((Scheme.Modules.pullback g).obj M)
  have := isScalarTower_cohomology R' Y ((Scheme.Modules.pullback g).obj M) 0
  let : ∀ W' : Y.Opens, Module R Γ((Scheme.Modules.pullback g).obj M, W') := fun _ ↦
    Module.compHom _ (algebraMap R R')
  have : ∀ W' : Y.Opens, IsScalarTower R R' Γ((Scheme.Modules.pullback g).obj M, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat R Γ(M, U ⊓ V) := ‹_›
  have hUV' : g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ := by simp [← Scheme.Hom.preimage_sup, hUV]
  -- The pullback map on `H⁰`, as an `R`-linear map; its scalar extension is the base change map.
  let h₁ : Cohomology M 0 →ₗ[R] Cohomology ((Scheme.Modules.pullback g).obj M) 0 :=
    (LinearMap.liftBaseChangeEquiv R').symm (cohomologyBaseChange H M 0)
  have h₁_apply (x : Cohomology M 0) : h₁ x = g.cohomologyPullback M 0 x := by simp [h₁]
  have hlift : h₁.liftBaseChange R' = cohomologyBaseChange H M 0 :=
    (LinearMap.liftBaseChangeEquiv R').apply_symm_apply _
  -- The rows `0 → H⁰ → Γ(U) × Γ(V) → Γ(U ∩ V)` on `X` and on `Y`, and the vertical pullbacks.
  let σU := g.pullbackSectionsBaseLinear M U H.toCommSq
  let σV := g.pullbackSectionsBaseLinear M V H.toCommSq
  have hσU := g.pullbackSectionsBaseLinear_apply M U H.toCommSq
  have hσV := g.pullbackSectionsBaseLinear_apply M V H.toCommSq
  have comm₁ := mayerVietorisSectionsRestrictionLinear_comm_cohomologyPullback (R' := R') M U V
    σU σV h₁ hσU hσV h₁_apply
  -- The preimage `g ⁻¹ᵁ (U ⊓ V)` is definitionally `g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V`, the overlap on which the
  -- Mayer–Vietoris difference over `Y` lands.
  have comm₂ := mayerVietorisSectionsDifferenceLinear_comm_pullbackSections (R' := R') M U V σU σV
    (g.pullbackSectionsBaseLinear M (U ⊓ V) H.toCommSq) hσU hσV
    (g.pullbackSectionsBaseLinear_apply M (U ⊓ V) H.toCommSq)
  let d := (mayerVietorisSectionsDifferenceLinear M U V).restrictScalars R
  have hd : Module.Flat R (Γ(M, U ⊓ V) ⧸ LinearMap.range d) := by
    let δ := (mayerVietorisBoundaryLinear M U V hUV).restrictScalars R
    have hk : LinearMap.ker δ = LinearMap.range d := by
      ext s
      exact SetLike.ext_iff.mp (ker_mayerVietorisBoundaryLinear M U V hUV) s
    have hδ : Function.Surjective δ :=
      mayerVietorisBoundaryLinear_surjective M U V hUV
        (subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0)
        (subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0)
    let e := (Submodule.quotEquivOfEq _ _ hk.symm).trans (δ.quotKerEquivOfSurjective hδ)
    exact Module.Flat.of_linearEquiv e
  let a := ((mayerVietorisSectionsRestrictionLinear M U V).comp
    (cohomologyZeroLinearEquiv M).toLinearMap).restrictScalars R
  have ht := lTensor_left_exact_of_flat_cokernel R' (a := a) (d := d)
    (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M U V hUV)
    (mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M U V hUV)
  rw [← hlift]
  apply IsBaseChange.liftBaseChange_bijective
  exact IsBaseChange.of_left_exact_of_lTensor R' comm₁ comm₂
    (IsBaseChange.prodMap (S := R') σU σV (g.isBaseChange_pullbackSections M U H hU)
      (g.isBaseChange_pullbackSections M V H hV))
    (g.isBaseChange_pullbackSections M (U ⊓ V) H hInter).liftBaseChange_injective
    ht.1 ht.2
    (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv _ _ _ hUV')
    (mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective _ _ _ hUV')


end CanonicalBaseChange

section ReducedProjectiveCurve

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
  [Flat (X ↘ Spec (.of R))]

local notation "f" => (X ↘ Spec (CommRingCat.of R))

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))⟩

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).IsProjectiveOver p.asIdeal.ResidueField :=
  isProjectiveOver_of_isPullbackSpecAlgebraMap (IsPullback.of_hasPullback _ _)

omit [IsNoetherianRing R] [IsReduced R] [X.IsProjectiveOver R] [Flat f] in
private theorem residueSquare (p : PrimeSpectrum R) :
    IsPullback (projectiveResidueFiberMap (X := X) p)
      (projectiveResidueFiber (X := X) p ↘ Spec (.of p.asIdeal.ResidueField)) f
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) :=
  IsPullback.of_hasPullback _ _

private abbrev fibreLineBundle (L : InvertibleSheaf X) (p : PrimeSpectrum R) :=
  (InvertibleSheaf.pullback (projectiveResidueFiberMap (X := X) p)).obj L

variable (L : InvertibleSheaf X)
  (h₀ : ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
    (Cohomology (fibreLineBundle L p).obj 0) = 1)

omit [IsNoetherianRing R] [IsReduced R] [Flat f] in
private theorem reduced_residue_fiber_dimension_le [RelativeDimensionLE 1 f] (p : PrimeSpectrum R) :
    topologicalKrullDim (projectiveResidueFiber (X := X) p) ≤ 1 := by
  have h : RelativeDimensionLE 1
      (projectiveResidueFiber (X := X) p ↘ Spec (.of p.asIdeal.ResidueField)) :=
    RelativeDimensionLE.of_isPullback (residueSquare (X := X) p)
  exact (relativeDimensionLE_iff_of_field _).mp h

include h₀ in
omit [IsReduced R] in
/-- When each fibre of a line bundle on a flat projective relative curve has one
section, its first cohomology has locally constant dimension on the base. -/
theorem isLocallyConstant_finrank_lineBundle_cohomology_one
    [RelativeDimensionLE 1 f] :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology (fibreLineBundle L p).obj 1) := by
  have hχ := isLocallyConstant_lineBundle_eulerCharBelow_residueFiber
    (R := R) (LineBundleClass.mk L) 2
    (fun p F _ n hn ↦ subsingleton_cohomology_of_projective_dim_le
      (K := p.asIdeal.ResidueField) 1 (reduced_residue_fiber_dimension_le (X := X) p) F hn)
  convert hχ.comp (fun x : ℤ ↦ (1 - x).toNat) using 1
  funext p
  simp only [Function.comp_apply, fibreLineBundle, LineBundleClass.pullback_mk,
    LineBundleClass.eulerCharBelow_mk, eulerCharBelow_two, show
      finrank p.asIdeal.ResidueField
        (Cohomology ((InvertibleSheaf.pullback (projectiveResidueFiberMap (X := X) p)).obj L).obj 0)
        = 1 from h₀ p, Nat.cast_one]
  omega

variable {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)

include h₀ hU hV hInter hUV in
/-- In the rank-one case on a reduced affine base, the first cohomology
module is flat, even when its rank is positive. -/
theorem flat_lineBundle_cohomology_one_of_rank_one [RelativeDimensionLE 1 f] :
    Module.Flat R (Cohomology L.obj 1) := by
  apply Module.flat_of_isLocallyConstant_finrank_fiber
  convert isLocallyConstant_finrank_lineBundle_cohomology_one L h₀ using 1
  funext p
  exact (finrank_cohomology_one_pullback_eq_finrank_fiber L.obj hU hV hInter hUV p
    (residueSquare (X := X) p)).symm

include h₀ hU hV hInter hUV in
/-- Rank-one global sections on a flat projective relative curve over a
reduced affine base commute canonically with all affine base changes. -/
theorem bijective_lineBundle_cohomologyBaseChange_zero_of_rank_one [RelativeDimensionLE 1 f]
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of A)) f
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    Function.Bijective (cohomologyBaseChange H L.obj 0) := by
  have : Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op (U ⊓ V))) :=
    flat_sections_of_flat_stalk R L.obj hInter
      (fun x ↦ invertibleSheaf_flat_baseStalk (R := R) L x)
  have := flat_lineBundle_cohomology_one_of_rank_one L h₀ hU hV hInter hUV
  exact bijective_cohomologyBaseChange_zero_of_flat_cohomology_one H L.obj hU hV hInter hUV

include h₀ in
/-- The actual direct image of a line bundle with one section on each
fibre over a reduced affine base is a line bundle. -/
theorem isInvertible_lineBundle_pushforward_of_rank_one :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of R))
      ((Scheme.Modules.pushforward f).obj L.obj) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  have hflat : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x) :=
    invertibleSheaf_flat_baseStalk L
  have hfin (n : ℕ) : Module.Finite R (Cohomology L.obj n) := inferInstance
  have hconst : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology (fibreLineBundle L p).obj 0) := by
    exact IsLocallyConstant.of_constant _ fun p q ↦ (h₀ p).trans (h₀ q).symm
  have := projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber
    L.obj hflat hfin (n := 0) hconst
  have : Module.Invertible R (Cohomology L.obj 0) := by
    apply Module.Invertible.of_rankAtStalk_eq_one
    intro p
    exact (rankAtStalk_cohomology_eq_finrank_cohomology_fiber
      L.obj hflat hfin (n := 0) hconst p).trans (h₀ p)
  let q := f
  let F := (Scheme.Modules.pushforward q).obj L.obj
  have : F.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward L.obj q
  have : Module.Invertible R (Cohomology F 0) :=
    Module.Invertible.congr (q.cohomologyZeroPushforwardBaseLinearEquiv (R := R) L.obj).symm
  exact isInvertible_sheaf_of_invertible_sections F

include h₀ hU hV hInter hUV in
set_option backward.isDefEq.respectTransparency false in
/-- Rank-one evaluation ideals commute with arbitrary affine base change.
Invertibility of the new direct image follows from the canonical comparison,
so the new base need not be reduced. -/
theorem abelEvaluationZeroIdeal_comap_of_rank_one_affine_baseChange [RelativeDimensionLE 1 f]
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of A)) f
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    let hN := isInvertible_lineBundle_pushforward_of_rank_one L h₀
    ∃ hN' : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of A))
        ((pushforward (Y ↘ Spec (.of A))).obj ((Scheme.Modules.pullback g).obj L.obj)),
      (abelEvaluationZeroIdeal f L hN).comap g =
        abelEvaluationZeroIdeal (Y ↘ Spec (.of A)) ((InvertibleSheaf.pullback g).obj L) hN' := by
  dsimp only
  let b := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hN := isInvertible_lineBundle_pushforward_of_rank_one L h₀
  have hcmp := isIso_pushforwardBaseChange_of_bijective_cohomology_zero H L.obj
    (bijective_lineBundle_cohomologyBaseChange_zero_of_rank_one L h₀ hU hV hInter hUV H)
  have hN' := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of A))).prop_of_iso
    (asIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app L.obj))
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback b
      ((Scheme.Modules.pushforward f).obj L.obj))
  exact ⟨hN', abelEvaluationZeroIdeal_comap_of_isIso H.toCommSq L hN hN'⟩

end ReducedProjectiveCurve

end

end GonalityDensity

#print axioms GonalityDensity.bijective_cohomologyBaseChange_zero_of_flat_cohomology_one
#print axioms GonalityDensity.isLocallyConstant_finrank_lineBundle_cohomology_one
#print axioms GonalityDensity.flat_lineBundle_cohomology_one_of_rank_one
#print axioms GonalityDensity.bijective_lineBundle_cohomologyBaseChange_zero_of_rank_one
#print axioms GonalityDensity.isInvertible_lineBundle_pushforward_of_rank_one
#print axioms GonalityDensity.abelEvaluationZeroIdeal_comap_of_rank_one_affine_baseChange
