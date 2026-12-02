import DensityHorizontalCommonRank
import SurfaceFrobeniusProjection
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic

/-!
# Intersection with a polarized curve component has the common finite rank
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

set_option backward.isDefEq.respectTransparency false in
/-- On a projective scheme over a smooth integral projective curve, the Cartier
intersection with a line bundle from the curve is its degree times the rank of
the divisor. The divisor is allowed to be reducible or nonreduced. -/
theorem classIntersectionNumber_of_finite_flat_cartier_curve
    {K : Type u} [Field K] {Y B : Scheme.{u}}
    [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    [B.Over (Spec (.of K))] [B.IsProjectiveOver K] [IsIntegral B]
    [SmoothOfRelativeDimension 1 (B ↘ Spec (.of K))]
    (g : Y ⟶ B) [g.IsOver (Spec (.of K))] {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) [IsFinite (J.subschemeι ≫ g)] [Flat (J.subschemeι ≫ g)]
    {d : ℕ} (hd : ∀ y, (J.subschemeι ≫ g).finrank y = d) (L : LineBundleClass B) :
    Chow.classIntersectionNumber K Y (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback g L) = (d : ℤ) * LineBundleClass.eulerDegree K L := by
  have hBdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (B ↘ Spec (.of K)) (n := 1)
  have hdim : topologicalKrullDim J.subscheme ≤ 1 :=
    (J.subschemeι ≫ g).topologicalKrullDim_le.trans hBdim.le
  have : J.subscheme.IsProjectiveOver K :=
    Scheme.IsProjectiveOver.of_isClosedImmersion K J.subschemeι
  have hL : LineBundleClass.eulerDegree K L⁻¹ = -LineBundleClass.eulerDegree K L := by
    have h := LineBundleClass.eulerDegree_mul_of_smooth K L L⁻¹
    rw [mul_inv_cancel, LineBundleClass.eulerDegree_one] at h
    linarith
  rw [classIntersectionNumber_eq_neg_eulerDegree_pullback_inv (k := K) hJ hdim,
    ← LineBundleClass.pullback_inv, LineBundleClass.pullback_comp,
    LineBundleClass.eulerDegree_pullback_of_finrank_eq K _ hd, hL]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- On any Cartesian restriction to a smooth integral curve of the finite
horizontal divisor, intersection with the pulled-back curve polarization is
its degree times the original generic rank. The restricted divisor is Cartier
automatically and is allowed to be reducible or nonreduced. -/
theorem classIntersectionNumber_restricted_finite_cartier_eq_generic_rank
    {K : Type u} [Field K] {X A Y B : Scheme.{u}}
    [IsIntegral X] [IsIntegral A] [IsLocallyNoetherian A]
    [∀ y : A, IsRegularLocalRing (A.presheaf.stalk y)]
    [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    [B.Over (Spec (.of K))] [B.IsProjectiveOver K] [IsIntegral B]
    [SmoothOfRelativeDimension 1 (B ↘ Spec (.of K))]
    (f : X ⟶ A) [SmoothOfRelativeDimension 1 f] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [IsFinite (I.subschemeι ≫ f)]
    {j : Y ⟶ X} {g : Y ⟶ B} [g.IsOver (Spec (.of K))] {i : B ⟶ A}
    (h : IsPullback j g f i) (L : LineBundleClass B) :
    letI : Flat (I.subschemeι ≫ f) := flat_finite_cartier_of_smooth_relative_curve f hI
    ∃ hJ : (I.comap j).IsEffectiveCartier,
      Chow.classIntersectionNumber K Y (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹
        (LineBundleClass.pullback g L) =
          ((I.subschemeι ≫ f).finrank (genericPoint A) : ℤ) * LineBundleClass.eulerDegree K L := by
  have hflat : Flat (I.subschemeι ≫ f) := flat_finite_cartier_of_smooth_relative_curve f hI
  have hRel : I.IsRelativeEffectiveCartier f :=
    (IdealSheafData.isRelativeEffectiveCartier_iff I f).mpr ⟨hI, hflat⟩
  have hJ : (I.comap j).IsEffectiveCartier := (hRel.comap_of_isPullback h).isEffectiveCartier
  obtain ⟨hFin, hFlat, hRank⟩ := finrank_finite_cartier_cartesian_restriction f hI h
  exact ⟨hJ, classIntersectionNumber_of_finite_flat_cartier_curve g hJ hRank L⟩

end

end GonalityDensity

#print axioms GonalityDensity.classIntersectionNumber_of_finite_flat_cartier_curve
#print axioms GonalityDensity.classIntersectionNumber_restricted_finite_cartier_eq_generic_rank
