import DensityPicardNonspecialLocus
import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.AffinePushforward
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Sections on a nonspecial relative Picard chart

On a flat projective family with two affine opens covering the source, a
line bundle with one section and vanishing first cohomology on each fibre
has a finite projective module of global sections of constant rank one.
The canonical map on sections is an isomorphism for arbitrary affine
changes of base.
-/

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme Module

namespace GonalityDensity

universe u

noncomputable section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
  [Flat (X ↘ Spec (.of R))]

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))⟩

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

omit [IsNoetherianRing R] [X.IsProjectiveOver R] in
private theorem flat_lineBundle_sections (L : InvertibleSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op U)) :=
  flat_sections_of_flat_stalk R L.obj hU (fun x ↦ invertibleSheaf_flat_baseStalk L x)

variable {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) (L : InvertibleSheaf X)
  (h₁ : ∀ p : PrimeSpectrum R,
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (projectiveResidueFiberMap (X := X) p)).obj L.obj) 1))

include hU hV hInter hUV h₁

omit [Flat (X ↘ Spec (.of R))] in
/-- Fibrewise vanishing gives vanishing over the affine base for a nonspecial line bundle. -/
theorem subsingleton_lineBundle_cohomology_one_of_residueFibers :
    Subsingleton (Cohomology L.obj 1) :=
  (subsingleton_cohomology_one_iff_forall_isMaximal (R := R) L.obj hU hV hInter hUV).mpr
    (fun p _ ↦ h₁ p)

/-- On the nonspecial locus, the canonical map on sections is bijective after any affine
base change, including nonflat base changes. -/
theorem bijective_lineBundle_cohomologyBaseChange_zero_of_residueFibers
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H L.obj 0) := by
  have := flat_lineBundle_sections (R := R) L hInter
  have := subsingleton_lineBundle_cohomology_one_of_residueFibers (R := R) hU hV hInter hUV L h₁
  exact bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H L.obj hU hV hInter hUV

/-- A fibrewise nonspecial line bundle with one section has a finite projective
rank-one module of global sections. Its formation is compatible with affine base
changes by the canonical comparison above. -/
theorem finite_projective_rankOne_lineBundle_cohomology_zero_of_residueFibers
    (h₀ : ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 0) = 1) :
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (Cohomology L.obj 0) p = 1 := by
  have := flat_lineBundle_sections (R := R) L hU
  have := flat_lineBundle_sections (R := R) L hV
  have := flat_lineBundle_sections (R := R) L hInter
  have := subsingleton_lineBundle_cohomology_one_of_residueFibers (R := R) hU hV hInter hUV L h₁
  have : Module.Flat R (Cohomology L.obj 0) :=
    flat_cohomology_zero_of_forall_isMaximal (R := R) L.obj hU hV hInter hUV
      (fun p _ ↦ h₁ p)
  have := Module.finitePresentation_of_finite R (Cohomology L.obj 0)
  refine ⟨inferInstance, Module.Flat.projective_of_finitePresentation, ?_⟩
  · intro p
    rw [← p.asIdeal.finrank_fiber_eq_rankAtStalk]
    let g := projectiveResidueFiberMap (X := X) p
    have H : IsPullback g (projectiveResidueFiber (X := X) p ↘ Spec (.of p.asIdeal.ResidueField))
        (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) :=
      IsPullback.of_hasPullback _ _
    rw [← finrank_cohomology_zero_pullback_eq_finrank_fiber p H L.obj hU hV hInter hUV]
    exact h₀ p

/-- The module of sections of a nonspecial rank-one Picard class is invertible. -/
theorem invertible_lineBundle_cohomology_zero_of_residueFibers
    (h₀ : ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 0) = 1) :
    Module.Invertible R (Cohomology L.obj 0) := by
  obtain ⟨hfin, hproj, hrank⟩ :=
    finite_projective_rankOne_lineBundle_cohomology_zero_of_residueFibers
      hU hV hInter hUV L h₁ h₀
  let _ := hfin
  let _ := hproj
  exact Module.Invertible.of_rankAtStalk_eq_one hrank

omit [IsNoetherianRing R] hU hV hInter hUV h₁ in
/-- An affine quasi-coherent sheaf with an invertible module of sections is invertible. -/
theorem isInvertible_sheaf_of_invertible_sections
    (F : (Spec (.of R)).Modules) [F.IsQuasicoherent]
    [Module.Invertible R (Cohomology F 0)] :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of R)) F := by
  let e := Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Spec (.of R)) F ≪≫ₗ
    F.globalSectionsModuleSpecΓLinearEquiv
  let M : ModuleCat R := (moduleSpecΓFunctor (R := .of R)).obj F
  have : Module.Invertible R M := Module.Invertible.congr e
  have htilde := isInvertible_tilde (R := .of R) M
  have hiso : IsIso F.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of R))).prop_of_iso
    (asIso F.fromTildeΓ) htilde

/-- On a nonspecial rank-one affine chart, the actual pushforward of the line bundle
is invertible on the base. -/
theorem isInvertible_lineBundle_pushforward_of_residueFibers
    (h₀ : ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 0) = 1) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of R))
      ((Scheme.Modules.pushforward (X ↘ Spec (.of R))).obj L.obj) := by
  let f := X ↘ Spec (.of R)
  let F := (Scheme.Modules.pushforward f).obj L.obj
  have : F.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward L.obj f
  have : Module.Invertible R (Cohomology L.obj 0) :=
    invertible_lineBundle_cohomology_zero_of_residueFibers hU hV hInter hUV L h₁ h₀
  let e : Cohomology F 0 ≃ₗ[R] Cohomology L.obj 0 :=
    f.cohomologyZeroPushforwardBaseLinearEquiv (R := R) L.obj
  have : Module.Invertible R (Cohomology F 0) := Module.Invertible.congr e.symm
  exact isInvertible_sheaf_of_invertible_sections F

end

end GonalityDensity

#print axioms GonalityDensity.subsingleton_lineBundle_cohomology_one_of_residueFibers
#print axioms GonalityDensity.bijective_lineBundle_cohomologyBaseChange_zero_of_residueFibers
#print axioms GonalityDensity.finite_projective_rankOne_lineBundle_cohomology_zero_of_residueFibers
#print axioms GonalityDensity.invertible_lineBundle_cohomology_zero_of_residueFibers
#print axioms GonalityDensity.isInvertible_lineBundle_pushforward_of_residueFibers
