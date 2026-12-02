import Theorem11FiniteProjectiveCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-! # Gluing the scheme map of a finite projective coordinate system

This is the commutative-ring version of the construction in `DensityCubeAmpleEmbeddingCharts`.
Its coordinate charts and structure morphisms use the specified affine base.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace Theorem11.AffineBase

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveSectionCoordinates

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  (C : ProjectiveSectionCoordinates f)

local notation "M" => C.line.obj
local notation "U[" i "]" => C.openAt i
local notation "s[" j "]" => C.sectionAt j
local notation "w[" i "]" => C.main i
local notation "S[" W "," j "]" => (M).presheaf.map (W : X.Opens).leTop.op s[j]
local notation "H" => MvPolynomial.homogeneousSubmodule C.coords k
local notation "B[" j "]" => Proj.basicOpen H (MvPolynomial.X j)

local instance coordinateLineInvertible :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M) := C.line.property

private theorem scalarFrameBijective (i : C.chartIndex) (W : X.Opens) (hW : W ≤ U[i]) :
    Function.Bijective (fun r : Γ(X, W) ↦ r • S[W, w[i]]) := by
  have h := (le_nonvanishingLocus_iff s[w[i]] W.leTop).mp
    (hW.trans (C.nonvanishing i).le) W (𝟙 W)
  simpa only [Category.id_comp] using h

/-- The regular normalized coordinate on the selected affine chart. -/
def chartRatio (i : C.chartIndex) (j : C.coords) : Γ(X, U[i]) :=
  Classical.choose ((scalarFrameBijective C i U[i] le_rfl).2 (S[U[i], j]))

theorem chartRatio_smul (i : C.chartIndex) (j : C.coords) :
    chartRatio C i j • S[U[i], w[i]] = S[U[i], j] :=
  Classical.choose_spec ((scalarFrameBijective C i U[i] le_rfl).2 (S[U[i], j]))

@[simp]
theorem chartRatio_main (i : C.chartIndex) : chartRatio C i w[i] = 1 :=
  (scalarFrameBijective C i U[i] le_rfl).1
    ((chartRatio_smul C i w[i]).trans (one_smul _ _).symm)

private theorem smul_restrict_frame (i : C.chartIndex) (j : C.coords) (W : X.Opens) (hW : W ≤ U[i]) :
    X.presheaf.map (homOfLE hW).op (chartRatio C i j) • S[W, w[i]] = S[W, j] := by
  have h : (M).presheaf.map (homOfLE hW).op (chartRatio C i j • S[U[i], w[i]]) =
      (M).presheaf.map (homOfLE hW).op (S[U[i], j]) :=
    congrArg ((M).presheaf.map (homOfLE hW).op) (chartRatio_smul C i j)
  have hComp (l : C.coords) : (M).presheaf.map (homOfLE hW).op (S[U[i], l]) = S[W, l] := by
    rw [← (M).presheaf.map_comp_apply, ← op_comp]
    rfl
  rwa [Scheme.Modules.map_smul, hComp, hComp] at h

private theorem chartRatio_basicOpen (i j : C.chartIndex) :
    X.basicOpen (chartRatio C i w[j]) = U[i] ⊓ U[j] := by
  have h := congrArg ((M).nonvanishingLocus (U := U[i])) (chartRatio_smul C i w[j])
  rw [nonvanishingLocus_smul, nonvanishingLocus_map, nonvanishingLocus_map,
    ← C.nonvanishing i, ← C.nonvanishing j, inf_idem,
    inf_eq_left.mpr (X.basicOpen_le _)] at h
  exact h

/-- The section-ring restriction through an inclusion of opens agrees with the ordinary
restriction before passing through the global-section identifications. -/
private theorem appTop_homOfLE_topIso_inv {V W : X.Opens} (h : W ≤ V) (r : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv r) =
      W.topIso.inv (X.presheaf.map (homOfLE h).op r) := by
  have hform : X.homOfLE h = (𝟙 X : X ⟶ X).resLE V W (by simpa using h) := by
    simp [Scheme.Hom.resLE_id]
  have he : (𝟙 X : X ⟶ X).appLE V W (by simpa using h) = X.presheaf.map (homOfLE h).op := by
    simp [Scheme.Hom.appLE]
  have heq : (X.homOfLE h).appTop =
      V.topIso.hom ≫ (𝟙 X : X ⟶ X).appLE V W (by simpa using h) ≫ W.topIso.inv :=
    (congrArg Scheme.Hom.appTop hform).trans (Scheme.Hom.resLE_app_top _ _)
  rw [heq, he]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

def chartEval (i : C.chartIndex) : MvPolynomial C.coords k →+* Γ(U[i].toScheme, ⊤) :=
  MvPolynomial.eval₂Hom (((Scheme.ΓSpecIso (.of k)).inv ≫ (U[i].ι ≫ f).appTop).hom)
    (fun j ↦ U[i].topIso.inv (chartRatio C i j))

@[simp]
theorem chartEval_X (i : C.chartIndex) (j : C.coords) :
    chartEval C i (MvPolynomial.X j) = U[i].topIso.inv (chartRatio C i j) := by
  simp [chartEval]

theorem chartEval_irrelevant (i : C.chartIndex) :
    (HomogeneousIdeal.irrelevant H).toIdeal.map (chartEval C i) = ⊤ := by
  rw [MvPolynomial.irrelevant_eq_span_X, Ideal.map_span, ← Set.range_comp, Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨w[i], by simp [chartRatio_main]⟩

/-- The polynomial projective map on a source chart where a coordinate is normalized to one. -/
def chartHom (i : C.chartIndex) : U[i].toScheme ⟶ Proj H :=
  Proj.fromOfGlobalSections H (chartEval C i) (chartEval_irrelevant C i)

private theorem chartHom_preimage (i j : C.chartIndex) :
    chartHom C i ⁻¹ᵁ B[w[j]] = U[i].ι ⁻¹ᵁ U[j] := by
  rw [chartHom, Proj.fromOfGlobalSections_preimage_basicOpen H _ _ one_pos
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k w[j])),
    chartEval_X]
  apply U[i].ι.image_injective
  change U[i].ι ''ᵁ U[i].toScheme.basicOpen (U[i].topIso.inv (chartRatio C i w[j])) =
    U[i].ι ''ᵁ (U[i].ι ⁻¹ᵁ U[j])
  rw [Scheme.Opens.ι_image_basicOpen_topIso_inv, chartRatio_basicOpen,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

private theorem overlapRescaling (i j : C.chartIndex) :
    let W := U[i] ⊓ U[j]
    ∃ c : Γ(W.toScheme, ⊤)ˣ, ∀ l : C.coords,
      (X.homOfLE (inf_le_right : W ≤ U[j])).appTop (chartEval C j (MvPolynomial.X l)) =
        c * (X.homOfLE (inf_le_left : W ≤ U[i])).appTop (chartEval C i (MvPolynomial.X l)) := by
  let W := U[i] ⊓ U[j]
  let rI := (X.presheaf.map (homOfLE (inf_le_left : W ≤ U[i])).op).hom
  let rJ := (X.presheaf.map (homOfLE (inf_le_right : W ≤ U[j])).op).hom
  let a := rJ (chartRatio C j w[i])
  let b := rI (chartRatio C i w[j])
  have ha : a • S[W, w[j]] = S[W, w[i]] := smul_restrict_frame C j w[i] W inf_le_right
  have hb : b • S[W, w[i]] = S[W, w[j]] := smul_restrict_frame C i w[j] W inf_le_left
  have hunit : a * b = 1 := by
    apply (scalarFrameBijective C i W inf_le_left).1
    change (a * b) • S[W, w[i]] = (1 : Γ(X, W)) • S[W, w[i]]
    rw [mul_smul, hb, ha, one_smul]
  let c : Γ(W.toScheme, ⊤)ˣ := Units.map W.topIso.inv.hom (Units.mkOfMulEqOne a b hunit)
  refine ⟨c, fun l ↦ ?_⟩
  rw [chartEval_X, chartEval_X, appTop_homOfLE_topIso_inv, appTop_homOfLE_topIso_inv]
  change W.topIso.inv (rJ (chartRatio C j l)) =
    W.topIso.inv a * W.topIso.inv (rI (chartRatio C i l))
  rw [← map_mul]
  apply congrArg (fun r : Γ(X, W) ↦ W.topIso.inv r)
  apply (scalarFrameBijective C j W inf_le_right).1
  change rJ (chartRatio C j l) • S[W, w[j]] = (a * rI (chartRatio C i l)) • S[W, w[j]]
  simp only [mul_smul, mul_comm a (rI (chartRatio C i l)), ha]
  rw [smul_restrict_frame C j l W inf_le_right, smul_restrict_frame C i l W inf_le_left]

private theorem chartHom_overlap (i j : C.chartIndex) :
    let W := U[i] ⊓ U[j]
    X.homOfLE (inf_le_left : W ≤ U[i]) ≫ chartHom C i =
      X.homOfLE (inf_le_right : W ≤ U[j]) ≫ chartHom C j := by
  let W := U[i] ⊓ U[j]
  let gI := X.homOfLE (inf_le_left : W ≤ U[i])
  let gJ := X.homOfLE (inf_le_right : W ≤ U[j])
  obtain ⟨c, hc⟩ := overlapRescaling C i j
  have hcoeff : gI ≫ U[i].ι ≫ f = gJ ≫ U[j].ι ≫ f := by simp [gI, gJ]
  have hscale (n : ℕ) (p : MvPolynomial C.coords k) (hp : p ∈ H n) :
      (gJ.appTop.hom.comp (chartEval C j)) p =
        c ^ n * (gI.appTop.hom.comp (chartEval C i)) p := by
    have hi : gI.appTop.hom.comp (chartEval C i) =
        MvPolynomial.eval₂Hom (((Scheme.ΓSpecIso (.of k)).inv ≫ (gI ≫ U[i].ι ≫ f).appTop).hom)
          (fun l ↦ gI.appTop (chartEval C i (MvPolynomial.X l))) := by
      ext <;> simp [chartEval, Category.assoc]
    have hj : gJ.appTop.hom.comp (chartEval C j) =
        MvPolynomial.eval₂Hom (((Scheme.ΓSpecIso (.of k)).inv ≫ (gJ ≫ U[j].ι ≫ f).appTop).hom)
          (fun l ↦ gJ.appTop (chartEval C j (MvPolynomial.X l))) := by
      ext <;> simp [chartEval, Category.assoc]
    rw [hi, hj, ← hcoeff]
    have hv : ∀ l : C.coords, gJ.appTop (chartEval C j (MvPolynomial.X l)) =
        (c : Γ(W.toScheme, ⊤)) * gI.appTop (chartEval C i (MvPolynomial.X l)) := hc
    rw [funext hv]
    exact (mem_homogeneousSubmodule _ _).mp hp |>.eval₂_const_mul
      (((Scheme.ΓSpecIso (.of k)).inv ≫ (gI ≫ U[i].ι ≫ f).appTop).hom)
      (fun l ↦ gI.appTop (chartEval C i (MvPolynomial.X l))) (c : Γ(W.toScheme, ⊤))
  change gI ≫ chartHom C i = gJ ≫ chartHom C j
  simp only [chartHom, Proj.fromOfGlobalSections_naturality]
  exact (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling H _ _ c hscale _).symm

private def chartCover : X.OpenCover := X.openCoverOfIsOpenCover C.openAt C.covers

private theorem chartHom_compatible (i j : C.chartIndex) :
    pullback.fst (U[i].ι) (U[j].ι) ≫ chartHom C i =
      pullback.snd (U[i].ι) (U[j].ι) ≫ chartHom C j := by
  let W := U[i] ⊓ U[j]
  let gI := X.homOfLE (inf_le_left : W ≤ U[i])
  let gJ := X.homOfLE (inf_le_right : W ≤ U[j])
  have h : IsPullback gI gJ U[i].ι U[j].ι := IsOpenImmersion.isPullback _ _ _ _
    (by simp [gI, gJ]) (by simp [gJ, Scheme.Hom.preimage_inf])
  rw [← cancel_epi h.isoPullback.hom, IsPullback.isoPullback_hom_fst_assoc,
    IsPullback.isoPullback_hom_snd_assoc]
  exact chartHom_overlap C i j

/-- A finite projective coordinate system gives a scheme morphism to polynomial projective space. -/
def toPolynomialProj : X ⟶ Proj H :=
  (chartCover C).glueMorphisms (chartHom C) (chartHom_compatible C)

@[reassoc]
theorem chart_comp_toPolynomialProj (i : C.chartIndex) :
    U[i].ι ≫ toPolynomialProj C = chartHom C i :=
  (chartCover C).ι_glueMorphisms _ _ i

/-- The inverse image of a selected standard open is the specified affine nonvanishing chart. -/
theorem toPolynomialProj_preimage (j : C.chartIndex) :
    toPolynomialProj C ⁻¹ᵁ B[w[j]] = U[j] := by
  ext x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (C.covers.symm ▸ Opens.mem_top x)
  let z : U[i].toScheme := ⟨x, hi⟩
  change z ∈ U[i].ι ⁻¹ᵁ (toPolynomialProj C ⁻¹ᵁ B[w[j]]) ↔
    z ∈ U[i].ι ⁻¹ᵁ U[j]
  rw [← Scheme.Hom.comp_preimage, chart_comp_toPolynomialProj, chartHom_preimage]

#print axioms chart_comp_toPolynomialProj
#print axioms toPolynomialProj_preimage

end ProjectiveSectionCoordinates

end
end Theorem11.AffineBase
