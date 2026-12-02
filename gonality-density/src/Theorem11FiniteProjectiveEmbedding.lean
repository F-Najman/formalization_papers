import Theorem11FiniteProjectiveCharts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-! # A proper scheme with an ample line bundle is projective over a commutative ring

This is the commutative-ring version of the construction in `DensityCubeAmpleProjectivity`.
Its coordinate charts and structure morphisms use the specified affine base.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open HomogeneousLocalization

namespace Theorem11.AffineBase

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveSectionCoordinates

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  (C : ProjectiveSectionCoordinates f)

local notation "U[" i "]" => C.openAt i
local notation "w[" i "]" => C.main i
local notation "H" => MvPolynomial.homogeneousSubmodule C.coords k
local notation "B[" j "]" => Proj.basicOpen H (MvPolynomial.X j)

private theorem coordinateDegreeOne (j : C.coords) :
    (MvPolynomial.X j : MvPolynomial C.coords k) ∈ H 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k j)

private theorem chartEvaluation_main (i : C.chartIndex) :
    chartEval C i (MvPolynomial.X w[i]) = 1 := by simp

private theorem chartCoeffFormula (i : C.chartIndex) (c : k) :
    U[i].topIso.inv (@algebraMap k Γ(X, U[i]) _ _ (f.sectionsAlgebra U[i]) c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (U[i].ι ≫ f).appTop).hom c := by
  let U := U[i]
  have he : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hc := Scheme.Hom.appLE_comp_appLE U.ι f ⊤ U ⊤
    (show U ≤ f ⁻¹ᵁ ⊤ by simp) U.ι_preimage_self.ge
  have hg : (U.ι ≫ f).appLE ⊤ ⊤ (by simp) = (U.ι ≫ f).appTop := by
    simp [Scheme.Hom.appLE]
  rw [f.algebraMap_sections, ← he, ← hg, ← hc]
  rfl

private theorem chartEval_surjective (i : C.chartIndex) :
    Function.Surjective (chartEval C i) := by
  let U := U[i]
  let := f.sectionsAlgebra U
  let e : MvPolynomial C.coords k →ₐ[k] Γ(X, U) := MvPolynomial.aeval (chartRatio C i)
  have heq : U.topIso.inv.hom.comp e.toRingHom = chartEval C i := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, e, aeval_C]
      refine (chartCoeffFormula C i c).trans ?_
      exact (MvPolynomial.eval₂Hom_C _ _ c).symm
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, e, aeval_X]
      exact (chartEval_X C i j).symm
  have hChart (r : Γ(X, U)) (j : C.coords)
      (h : C.line.obj.presheaf.map U.leTop.op (C.sectionAt j) =
        r • C.line.obj.presheaf.map U.leTop.op (C.sectionAt w[i])) :
      chartRatio C i j = r := by
    let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X C.line.obj := C.line.property
    have h₀ : U ≤ C.line.obj.nonvanishingLocus (C.sectionAt w[i]) := (C.nonvanishing i).le
    have h₁ := (le_nonvanishingLocus_iff (C.sectionAt w[i]) U.leTop).mp h₀ U (𝟙 U)
    apply h₁.1
    simpa only [Category.id_comp] using (chartRatio_smul C i j).trans h
  have hSurj : Function.Surjective e := by
    rw [← AlgHom.range_eq_top]
    change (MvPolynomial.aeval (R := k) (chartRatio C i)).range = ⊤
    rw [← Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨T, hT, hR⟩ := C.generates i
    apply top_unique
    rw [← hT]
    apply Algebra.adjoin_mono
    intro r hr
    obtain ⟨j, hj⟩ := hR r hr
    exact ⟨j, hChart r j hj⟩
  rw [← heq]
  exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).2.comp hSurj

private abbrev chartTarget (i : C.chartIndex) :
    Spec (.of (Away H (MvPolynomial.X w[i]))) ⟶ Proj H :=
  Proj.awayι H (MvPolynomial.X w[i]) (coordinateDegreeOne C w[i]) one_pos

private abbrev chartRingMap (i : C.chartIndex) :
    Away H (MvPolynomial.X w[i]) →+* Γ(U[i].toScheme, ⊤) :=
  Away.lift H (chartEval C i) (chartEvaluation_main C i ▸ isUnit_one)

private def chartEmbedding (i : C.chartIndex) :
    U[i].toScheme ⟶ Spec (.of (Away H (MvPolynomial.X w[i]))) :=
  U[i].toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartRingMap C i))

private theorem chartEmbedding_comp (i : C.chartIndex) :
    chartEmbedding C i ≫ chartTarget C i = chartHom C i := by
  rw [chartEmbedding, Category.assoc, chartHom]
  exact (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := H) (chartEval C i)
    (chartEval_irrelevant C i) one_pos (coordinateDegreeOne C w[i])
      (chartEvaluation_main C i ▸ isUnit_one)).symm

private theorem isClosedImmersion_chartEmbedding (i : C.chartIndex) :
    IsClosedImmersion (chartEmbedding C i) := by
  have hEval := chartEval_surjective C i
  have h := RingHom.lift_comp_aeval_awayXRatio (chartEval C i) w[i] (chartEvaluation_main C i)
  have hMap : Function.Surjective (chartRingMap C i) := by
    intro b
    obtain ⟨p, rfl⟩ := hEval b
    exact ⟨MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio w[i]) p, DFunLike.congr_fun h p⟩
  have hAff : IsAffine U[i].toScheme := C.affine i
  have hcl := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (chartRingMap C i)) hMap
  unfold chartEmbedding
  infer_instance

private theorem chartHom_over (i : C.chartIndex) :
    chartHom C i ≫ Proj.toSpecCoeff H = U[i].ι ≫ f := by
  rw [chartHom, Proj.toSpecCoeff_def, ← Category.assoc, Proj.fromOfGlobalSections_toSpecZero,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : ((chartEval C i).comp (algebraMap (H 0) (MvPolynomial C.coords k))).comp
      (algebraMap k (H 0)) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (U[i].ι ≫ f).appTop).hom := by
    ext r
    change chartEval C i ((algebraMap k (MvPolynomial C.coords k)) r) = _
    rw [chartEval]
    exact MvPolynomial.eval₂Hom_C _ _ r
  rw [h, CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

/-- The glued morphism is over the specified base ring. -/
theorem toPolynomialProj_over : toPolynomialProj C ≫ Proj.toSpecCoeff H = f := by
  let e := X.openCoverOfIsOpenCover C.openAt C.covers
  apply e.hom_ext
  exact fun i ↦ (chart_comp_toPolynomialProj_assoc C i _).trans (chartHom_over C i)

private theorem closedRestriction (i : C.chartIndex) :
    IsClosedImmersion (toPolynomialProj C ∣_ B[w[i]]) := by
  have hRange : (chartTarget C i).opensRange = B[w[i]] := Proj.opensRange_awayι _ _ _ _
  have hcart : IsPullback (chartEmbedding C i) (U[i].ι) (chartTarget C i)
      (toPolynomialProj C) := IsOpenImmersion.isPullback _ _ _ _
    ((chart_comp_toPolynomialProj C i).trans (chartEmbedding_comp C i).symm)
    (by rw [hRange, toPolynomialProj_preimage, Scheme.Opens.opensRange_ι])
  have h₀ := isClosedImmersion_chartEmbedding C i
  have h₁ : IsClosedImmersion (pullback.snd (toPolynomialProj C) (chartTarget C i)) := by
    rw [← hcart.flip.isoPullback_inv_snd]
    infer_instance
  rw [← hRange]
  exact (MorphismProperty.arrow_mk_iso_iff _ (morphismRestrictOpensRange _ _)).mpr h₁

/-- The polynomial map from a projective coordinate system on a proper scheme is a closed
immersion, using the chart rings and properness to close its image. -/
theorem isClosedImmersion_toPolynomialProj [IsProper f] :
    IsClosedImmersion (toPolynomialProj C) := by
  let g := toPolynomialProj C
  have hgComp : IsProper (g ≫ Proj.toSpecCoeff H) := by rw [toPolynomialProj_over]; infer_instance
  have hgProper : IsProper g := IsProper.of_comp g (Proj.toSpecCoeff H)
  have hg : IsImmersion g := by
    refine IsZariskiLocalAtTarget.of_range_subset_iSup (fun i ↦ B[w[i]]) ?_
      (fun i ↦ by have := closedRestriction C i; infer_instance)
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (C.covers.symm ▸ Opens.mem_top x)
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    change x ∈ (toPolynomialProj C) ⁻¹ᵁ B[w[i]]
    rwa [toPolynomialProj_preimage]
  exact IsClosedImmersion.of_isPreimmersion _ g.isClosedMap.isClosed_range

end ProjectiveSectionCoordinates

/-- Over a commutative ring, a proper scheme with an ample line bundle is projective in the native
closed-immersion definition. -/
theorem isProjectiveOver_of_proper_of_ample
    {k : Type u} [CommRing k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsProper f]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    X.IsProjectiveOver k := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨C⟩ := nonempty_projectiveSectionCoordinates_of_isAmple f L hL
  have := C.finite
  have := C.isClosedImmersion_toPolynomialProj
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : C.toPolynomialProj.IsOver (Spec (.of k)) := ⟨C.toPolynomialProj_over⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k C.toPolynomialProj

#print axioms ProjectiveSectionCoordinates.isClosedImmersion_toPolynomialProj
#print axioms isProjectiveOver_of_proper_of_ample

end
end Theorem11.AffineBase
