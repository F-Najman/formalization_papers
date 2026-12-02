import DensitySmoothCurveClopenComponents

/-!
# The common good open on each component of a polarized curve section
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj
open scoped Function

namespace GonalityDensity

universe u v

noncomputable section

open Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A smooth integral curve component meets the complement of every closed
locus whose inverse image on the whole curve has dimension at most zero. -/
theorem dense_component_preimage_compl_of_dim_le_zero
    {K : Type u} [Field K] {B Y : Scheme.{u}} (c : B ⟶ Spec (.of K))
    (j : B ⟶ Y) (U : B.Opens) [IsIntegral U.toScheme]
    [SmoothOfRelativeDimension 1 (U.ι ≫ c)] {Z : Set Y} (hZ : IsClosed Z)
    (hdim : topologicalKrullDim ↥(j ⁻¹' Z) ≤ 0) :
    Dense ((U.ι ≫ j) ⁻¹' Zᶜ) := by
  apply (hZ.isOpen_compl.preimage (U.ι ≫ j).continuous).dense
  by_contra h
  have hs (x : U.toScheme) : U.ι x ∈ j ⁻¹' Z := by
    by_contra hn
    exact h ⟨x, by simpa only [Set.mem_preimage, Set.mem_compl_iff,
      Scheme.Hom.comp_apply] using hn⟩
  let p : U.toScheme → (j ⁻¹' Z) := fun x ↦ ⟨U.ι x, hs x⟩
  have hp : IsInducing p :=
    (IsInducing.of_comp_iff IsInducing.subtypeVal).mp U.ι.isEmbedding.isInducing
  have hcurve := topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ c) (n := 1)
  have hle := hp.topologicalKrullDim_le.trans hdim
  rw [hcurve] at hle
  norm_num at hle

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual common polarized curve section can be partitioned into finitely
many integral, geometrically connected, smooth projective curve components.
Each component has a dense open in every prescribed good locus. -/
theorem exists_common_polarized_curve_components_meeting_good_opens
    {K σ : Type u} [Field K] [Fintype σ] [DecidableEq σ] [IsAlgClosed K]
    {ι : Type v} [Finite ι] (m : ℕ) {Y : Scheme.{u}} [Nonempty Y]
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    [SmoothOfRelativeDimension (m + 1) (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))]
    (Z : ι → Set Y) (hZ : ∀ l, IsClosed (Z l)) (hdim : ∀ l, topologicalKrullDim (Z l) ≤ m) :
    ∃ (B : Scheme.{u}) (j : B ⟶ Y), Nonempty B ∧
      Nonempty (PolarizedCartierFlag
        (LineBundleClass.pullback f (LineBundleClass.mk (polynomialTwistingLine K σ)))
        B j m) ∧
      ∃ (J : Type u) (_ : Fintype J) (U : J → B.Opens),
        (⨆ t, U t = ⊤) ∧ Pairwise (Disjoint on U) ∧
        ∀ t, IsIntegral (U t).toScheme ∧
          let c := (U t).ι ≫ j ≫ f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)
          GeometricallyConnected c ∧ SmoothOfRelativeDimension 1 c ∧
          letI : (U t).toScheme.Over (Spec (.of K)) := ⟨c⟩
          (U t).toScheme.IsProjectiveOver K ∧ ∀ l, Dense (((U t).ι ≫ j) ⁻¹' (Z l)ᶜ) := by
  obtain ⟨B, j, hB, hSmooth, ⟨flag⟩, hBdim⟩ := exists_common_polarized_smooth_curve_flag m f Z hZ hdim
  let c := j ≫ f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)
  let : B.Over (Spec (.of K)) := ⟨c⟩
  have hEmb : IsClosedImmersion j := flag.isClosedImmersion
  have hio : (j ≫ f).IsOver (Spec (.of K)) := ⟨Category.assoc _ _ _⟩
  have hProj : B.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K (j ≫ f)
  have hSmooth' : SmoothOfRelativeDimension 1 c := hSmooth
  obtain ⟨J, hJ, U, hU, hdU, hcomponents⟩ := exists_finite_clopen_smooth_geometric_components c hProj 1
  refine ⟨B, j, hB, ⟨flag⟩, J, hJ, U, hU, hdU, fun t ↦ ?_⟩
  obtain ⟨hIt, hGt, hSt, hPt⟩ := hcomponents t
  exact ⟨hIt, hGt, hSt, hPt, fun l ↦
    dense_component_preimage_compl_of_dim_le_zero c j (U t) (hZ l) (hBdim l)⟩

end

end GonalityDensity

#print axioms GonalityDensity.dense_component_preimage_compl_of_dim_le_zero
#print axioms GonalityDensity.exists_common_polarized_curve_components_meeting_good_opens
