import DensityOpenCartierOverlap
import DensityCommonPolarizedCurveFlag

/-!
# A single smooth product slice for all Cartier overlaps

Common-slice avoidance and open-local Cartier descent provide the complete
possibly disconnected surface and the same partition into integral surfaces.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry Proj
open scoped Function

namespace GonalityDensity

universe u v

noncomputable section

open Scheme Scheme.IdealSheafData

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K σ : Type u} [Field k] [Field K] [IsAlgClosed K] [Fintype σ] [DecidableEq σ]
  {A C : Scheme.{u}} (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (c : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]

local notation "G" => (pullback a g : Scheme)
local notation "d" => pullback.snd a g
local notation "X" => (pullback c d : Scheme)
local notation "π" => pullback.snd c d
local notation "H" => LineBundleClass.mk (polynomialTwistingLine K σ)

set_option backward.isDefEq.respectTransparency false in
/-- The actual common polarized product surface keeps relative Cartier data for the
first divisor and all specified Cartier overlaps on the full disconnected slice. -/
theorem exists_full_common_product_slice
    {ι : Type v} [Finite ι] (m : ℕ) [Nonempty G]
    (f : G ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    (hf : f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K) = d)
    [SmoothOfRelativeDimension (m + 1) d]
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier π)
    [IsFinite (I.subschemeι ≫ π)] [Surjective (I.subschemeι ≫ π)]
    (J : ι → (X).IdealSheafData) (hJ : ∀ l, (J l).IsEffectiveCartier)
    (hProper : ∀ l, ((J l).comap I.subschemeι).IsEffectiveCartier) :
    ∃ (B : Scheme.{u}) (i : B ⟶ G), Nonempty B ∧
      Nonempty (PolarizedCartierFlag (LineBundleClass.pullback f H) B i m) ∧
      let b := i ≫ d
      let j := productGeometricCurveSection a g b i rfl c
      let r := pullback.snd c b
      let Is := I.comap j
      SmoothOfRelativeDimension 1 b ∧ Is.IsRelativeEffectiveCartier r ∧
      IsFinite (Is.subschemeι ≫ r) ∧
      (∀ l, ((J l).comap j).IsEffectiveCartier ∧
        (((J l).comap j).comap Is.subschemeι).IsEffectiveCartier) ∧
      ∃ (L : Type u) (_ : Fintype L) (U : L → B.Opens),
        (⨆ t, U t = ⊤) ∧ Pairwise (Disjoint on U) ∧
        ∀ t, GeometricallyConnected ((U t).ι ≫ b) := by
  let : (G).Over (Spec (.of K)) := ⟨d⟩
  have : f.IsOver (Spec (.of K)) := ⟨hf⟩
  have : (G).IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K f
  have : IsNoetherian G := isNoetherian_of_finiteType (G ↘ Spec (.of K))
  have : SmoothOfRelativeDimension (m + 1)
      (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) := hf.symm ▸ inferInstance
  let Z (l : ι) := projectedCartierOverlap π I (J l)
  have hZ (l : ι) : IsClosed (Z l) := isClosed_projectedCartierOverlap π I (J l)
  have hGdim : topologicalKrullDim G = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension d
  have hZd (l : ι) : topologicalKrullDim (Z l) ≤ m :=
    topologicalKrullDim_projectedCartierOverlap_le π (hProper l) hGdim.le
  obtain ⟨B, i, hB, hSmooth, ⟨flag⟩, hDim⟩ :=
    exists_common_polarized_smooth_curve_flag m f Z hZ hZd
  let b := i ≫ d
  let j := productGeometricCurveSection a g b i rfl c
  let r := pullback.snd c b
  let Is := I.comap j
  let : B.Over (Spec (.of K)) := ⟨b⟩
  have hb : SmoothOfRelativeDimension 1 b := by
    simpa only [b, ← hf, Category.assoc] using hSmooth
  have : IsClosedImmersion i := flag.isClosedImmersion
  have : i.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hBP : B.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K i
  obtain ⟨L, hL, U, hCov, hDisj, hComp⟩ := exists_finite_clopen_smooth_geometric_components b hBP 1
  have hSq : IsPullback j r π i := isPullback_productGeometricCurveSection a g b i rfl c
  have hIs : Is.IsRelativeEffectiveCartier r := hI.comap_of_isPullback hSq
  have hFinite : IsFinite (Is.subschemeι ≫ r) :=
    MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap _ hSq) inferInstance
  refine ⟨B, i, hB, ⟨flag⟩, hb, hIs, hFinite, fun l ↦ ?_,
    L, hL, U, hCov, hDisj, fun t ↦ (hComp t).2.1⟩
  apply isEffectiveCartier_overlap_of_product_clopen c b U hCov Is ((J l).comap j)
  intro t
  let it := (U t).ι ≫ i
  let bt := (U t).ι ≫ b
  have hit : it ≫ d = bt := Category.assoc _ _ _
  let jt := productGeometricCurveSection a g bt it hit c
  let rt := pullback.snd c bt
  let It := I.comap jt
  let v := productClopenComponentMap c b (U t)
  have hv : v ≫ j = jt := productClopenComponentMap_comp_geometricCurveSection a g c b i rfl (U t)
  have hIsoI : Is.comap v = It := by rw [show Is = I.comap j from rfl, ← comap_comp, hv]
  have hIsoJ : ((J l).comap j).comap v = (J l).comap jt := by rw [← comap_comp, hv]
  change (((J l).comap j).comap v).IsEffectiveCartier ∧
    ((((J l).comap j).comap v).comap (Is.comap v).subschemeι).IsEffectiveCartier
  rw [hIsoI, hIsoJ]
  obtain ⟨hInt, hConn, hBt, hProj⟩ := hComp t
  have hSq' : IsPullback jt rt π it := isPullback_productGeometricCurveSection a g bt it hit c
  obtain ⟨hSmoothY, _, _, hYInt, _⟩ := product_geometric_curves_geometry c bt
  have : IsIntegral (pullback c bt : Scheme) := hYInt
  have : Smooth (pullback.fst c bt ≫ c) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular (pullback c bt : Scheme) := IsRegular.of_smooth (pullback.fst c bt ≫ c)
  have : (pullback c bt : Scheme).IsCohenMacaulay := inferInstance
  have hIt : It.IsRelativeEffectiveCartier rt := hI.comap_of_isPullback hSq'
  have : Flat (It.subschemeι ≫ rt) := hIt.flat
  have hAvoid : it (genericPoint (U t).toScheme) ∉ Z l :=
    (genericPoint_spec (U t).toScheme).mem_open_set_iff
      ((hZ l).isOpen_compl.preimage it.continuous) |>.mpr (by
        have hDense := dense_component_preimage_compl_of_dim_le_zero b i (U t) (hZ l) (hDim l)
        simpa only [Set.univ_inter, it] using hDense.nonempty)
  have hP : (((J l).comap jt).comap It.subschemeι).IsEffectiveCartier :=
    isEffectiveCartier_restricted_overlap_of_generic_avoidance hSq'.w (hJ l)
      hIt.isEffectiveCartier hAvoid
  have : Surjective (It.subschemeι ≫ rt) :=
    MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap _ hSq') inferInstance
  have : Nonempty It.subscheme := (It.subschemeι ≫ rt).surjective.nonempty
  obtain ⟨y, hy⟩ := hP.dense_support_compl.nonempty
  have hy' : jt (It.subschemeι y) ∉ (J l).support := by
    change y ∉ ((((J l).comap jt).comap It.subschemeι).support : Set It.subscheme) at hy
    simpa only [support_comap, Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe] using! hy
  exact ⟨(hJ l).comap_of_isIntegral jt ((genericPoint_specializes (It.subschemeι y)).mem_open
    ((J l).support.isClosed.isOpen_compl.preimage jt.continuous) hy'), hP⟩

#print axioms exists_full_common_product_slice

end
end GonalityDensity
