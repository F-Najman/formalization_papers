import DensityWeightedRealHodge
import DensityPolynomialHyperplaneClass
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Hodge nonpositivity for the polynomial hyperplane construction

The projective embedding from polynomial coordinates uses the same twisting
line bundle as the symmetric-algebra projective spectrum in the Hodge proof.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K σ : Type u) [Field K]

/-- The standard graded presentation preserves the polarization. -/
theorem polynomialProjectiveEmbedding_pullback_twistingLine :
    LineBundleClass.pullback (Proj.polynomialProjectiveEmbedding K σ)
      (LineBundleClass.mk (symmetricProjectiveTwistingLine K (σ →₀ K) 1)) =
      LineBundleClass.mk (polynomialTwistingLine K σ) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  let f := MvPolynomial.symmetricPresentation K σ
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f
    (MvPolynomial.symmetricPresentation_surjective K σ)
  exact ⟨Proj.pullbackTwistingSheafIso f hf
    (_root_.SymmetricAlgebra.ι K (σ →₀ K))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (σ →₀ K))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (σ →₀ K) id (by simp)) 1⟩

variable {K σ} [Fintype σ] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  [Y.IsProjectiveOver K] [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

set_option backward.isDefEq.respectTransparency false in
/-- A smooth geometrically connected cut from the actual polynomial-coordinate
hyperplane system supplies real Hodge nonpositivity. -/
theorem realSurface_hodge_nonpos_of_smooth_polynomial_hyperplane
    (hdim : topologicalKrullDim Y = 2)
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    (a : σ → K) (hI : ((polynomialLinearHyperplaneIdeal a).comap f).IsEffectiveCartier)
    [SmoothOfRelativeDimension 1
      (((polynomialLinearHyperplaneIdeal a).comap f).subscheme ↘ Spec (.of K))]
    [GeometricallyConnected (((polynomialLinearHyperplaneIdeal a).comap f).subscheme ↘ Spec (.of K))]
    {T P : RealPicard Y} (hT : 0 < realSurfaceIntersectionForm (k := K) hdim.le T T)
    (hOrth : realSurfaceIntersectionForm (k := K) hdim.le P T = 0) :
    realSurfaceIntersectionForm (k := K) hdim.le P P ≤ 0 := by
  let j := f ≫ Proj.polynomialProjectiveEmbedding K σ
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (f ≫ Proj.polynomialProjectiveEmbedding K σ))
  have : Module.Finite K (σ →₀ K) := Module.Finite.finsupp
  have hClass : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback j (LineBundleClass.mk (symmetricProjectiveTwistingLine K (σ →₀ K) 1)) := by
    rw [polynomialLinearHyperplaneIdeal_pullback_class f a hI,
      show j = f ≫ Proj.polynomialProjectiveEmbedding K σ from rfl,
      ← LineBundleClass.pullback_comp, polynomialProjectiveEmbedding_pullback_twistingLine]
  exact realSurface_hodge_nonpos_of_smooth_hyperplane K hdim hI (σ →₀ K) j hClass hT hOrth

/-- The same polynomial hyperplane criterion applies to the restriction of
ambient real Picard classes to a surface component. -/
theorem realSliced_hodge_nonpos_of_smooth_polynomial_hyperplane
    {X : Scheme.{u}} (j : Y ⟶ X) (hdim : topologicalKrullDim Y = 2)
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    (a : σ → K) (hI : ((polynomialLinearHyperplaneIdeal a).comap f).IsEffectiveCartier)
    [SmoothOfRelativeDimension 1
      (((polynomialLinearHyperplaneIdeal a).comap f).subscheme ↘ Spec (.of K))]
    [GeometricallyConnected (((polynomialLinearHyperplaneIdeal a).comap f).subscheme ↘ Spec (.of K))]
    {T P : RealPicard X} (hT : 0 < realSlicedIntersectionForm K j hdim.le T T)
    (hOrth : realSlicedIntersectionForm K j hdim.le P T = 0) :
    realSlicedIntersectionForm K j hdim.le P P ≤ 0 :=
  realSurface_hodge_nonpos_of_smooth_polynomial_hyperplane hdim f a hI hT hOrth

/-- In the product normalization the sum of the vertical and horizontal
classes is a positive reference class for the component Hodge inequality. -/
theorem realSliced_hodge_nonpos_of_polynomial_hyperplane_and_factor_classes
    {X : Scheme.{u}} (j : Y ⟶ X) (hdim : topologicalKrullDim Y = 2)
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    (a : σ → K) (hI : ((polynomialLinearHyperplaneIdeal a).comap f).IsEffectiveCartier)
    [SmoothOfRelativeDimension 1
      (((polynomialLinearHyperplaneIdeal a).comap f).subscheme ↘ Spec (.of K))]
    [GeometricallyConnected (((polynomialLinearHyperplaneIdeal a).comap f).subscheme ↘ Spec (.of K))]
    (V H : RealPicard X)
    (hVV : realSlicedIntersectionForm K j hdim.le V V = 0)
    (hHH : realSlicedIntersectionForm K j hdim.le H H = 0)
    (hVH : 0 < realSlicedIntersectionForm K j hdim.le V H)
    (P : RealPicard X)
    (hPV : realSlicedIntersectionForm K j hdim.le P V = 0)
    (hPH : realSlicedIntersectionForm K j hdim.le P H = 0) :
    realSlicedIntersectionForm K j hdim.le P P ≤ 0 := by
  let B := realSlicedIntersectionForm K j hdim.le
  have hSymm : B.IsSymm := realSlicedIntersectionForm_isSymm K j hdim.le
  have hT : 0 < B (V + H) (V + H) := by
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hSymm.eq H V]
    change 0 < realSlicedIntersectionForm K j hdim.le V V +
      realSlicedIntersectionForm K j hdim.le V H +
      (realSlicedIntersectionForm K j hdim.le V H + realSlicedIntersectionForm K j hdim.le H H)
    linarith
  have hOrth : B P (V + H) = 0 := by
    change realSlicedIntersectionForm K j hdim.le P (V + H) = 0
    rw [LinearMap.BilinForm.add_right, hPV, hPH, add_zero]
  exact realSliced_hodge_nonpos_of_smooth_polynomial_hyperplane j hdim f a hI hT hOrth

#print axioms realSliced_hodge_nonpos_of_polynomial_hyperplane_and_factor_classes
#print axioms realSliced_hodge_nonpos_of_smooth_polynomial_hyperplane
#print axioms polynomialProjectiveEmbedding_pullback_twistingLine
#print axioms realSurface_hodge_nonpos_of_smooth_polynomial_hyperplane

end
end GonalityDensity
