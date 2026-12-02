import DensityCartierSliceProperness
import DensityCommonCurveGoodLoci
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay

/-!
# A common polarized curve section for proper Cartier intersections

The bad loci for all specified intersections are the projected overlaps.
The complete-intersection flag cuts these loci down to dimension zero
simultaneously. Each smooth component of the curve therefore gives the
actual proper Cartier intersections on its inverse-image surface.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Proj MvPolynomial TauCeti TauCeti.AlgebraicGeometry
open scoped Function

namespace GonalityDensity

universe u v

noncomputable section

open Scheme Scheme.IdealSheafData

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously find a common polarized slice with proper intersections
against a finite family of divisors. The ambient properness hypotheses
are on the actual ideal on the finite horizontal divisor. The conclusion
gives Cartier intersections on each actual inverse-image surface. -/
theorem exists_common_polarized_curve_for_cartier_intersections
    {K σ : Type u} [Field K] [IsAlgClosed K] [Fintype σ] [DecidableEq σ]
    {ι : Type v} [Finite ι] (m : ℕ) {X A : Scheme.{u}} [Nonempty A]
    (f : A ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    [SmoothOfRelativeDimension (m + 1) (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))]
    (p : X ⟶ A) [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]
    {I : X.IdealSheafData} (hI : I.IsRelativeEffectiveCartier p)
    [IsFinite (I.subschemeι ≫ p)] [Surjective (I.subschemeι ≫ p)]
    (J : ι → X.IdealSheafData) (hJ : ∀ l, (J l).IsEffectiveCartier)
    (hProper : ∀ l, ((J l).comap I.subschemeι).IsEffectiveCartier) :
    ∃ (B : Scheme.{u}) (i : B ⟶ A), Nonempty B ∧
      Nonempty (PolarizedCartierFlag
        (LineBundleClass.pullback f (LineBundleClass.mk (polynomialTwistingLine K σ)))
        B i m) ∧
      ∃ (L : Type u) (_ : Fintype L) (U : L → B.Opens),
        (⨆ t, U t = ⊤) ∧ Pairwise (Disjoint on U) ∧
        ∀ t,
          let a := f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)
          let j := (U t).ι ≫ i
          let b := j ≫ a
          let Y := pullback p j
          let e : Y ⟶ X := pullback.fst p j
          let q : Y ⟶ (U t).toScheme := pullback.snd p j
          let Is := I.comap e
          IsIntegral (U t).toScheme ∧ SmoothOfRelativeDimension 1 b ∧
          IsIntegral Y ∧ SmoothOfRelativeDimension 2 (q ≫ b) ∧
          Is.IsRelativeEffectiveCartier q ∧ Nonempty Is.subscheme ∧
          ∀ l, ((J l).comap e).IsEffectiveCartier ∧
            (((J l).comap e).comap Is.subschemeι).IsEffectiveCartier := by
  let a := f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)
  let : A.Over (Spec (.of K)) := ⟨a⟩
  have : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : A.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K f
  have : IsNoetherian A := isNoetherian_of_finiteType (A ↘ Spec (.of K))
  let Z (l : ι) : Set A := projectedCartierOverlap p I (J l)
  have hZ (l : ι) : IsClosed (Z l) := isClosed_projectedCartierOverlap p I (J l)
  have hA : topologicalKrullDim A = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension a
  have hZd (l : ι) : topologicalKrullDim (Z l) ≤ m :=
    topologicalKrullDim_projectedCartierOverlap_le p (hProper l) hA.le
  obtain ⟨B, i, hB, hFlag, L, hL, U, hCov, hDisj, hComp⟩ :=
    exists_common_polarized_curve_components_meeting_good_opens m f Z hZ hZd
  refine ⟨B, i, hB, hFlag, L, hL, U, hCov, hDisj, fun t ↦ ?_⟩
  dsimp only
  let j := (U t).ι ≫ i
  let b := j ≫ a
  let Y := pullback p j
  let e := (pullback.fst p j : Y ⟶ X)
  let q := (pullback.snd p j : Y ⟶ (U t).toScheme)
  let Is := I.comap e
  obtain ⟨hUInt, hUConn, hUSmooth, hUProj, hDense⟩ := hComp t
  have : IsIntegral (U t).toScheme := hUInt
  have hBSmooth : SmoothOfRelativeDimension 1 b := by
    simpa only [b, j, a, Category.assoc] using hUSmooth
  have : Smooth b := SmoothOfRelativeDimension.smooth 1 b
  have : IsLocallyNoetherian (U t).toScheme := LocallyOfFiniteType.isLocallyNoetherian b
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : IsIntegral (Y : Scheme) := inferInstanceAs (IsIntegral (pullback p j : Scheme))
  have hYSmooth : SmoothOfRelativeDimension 2 (q ≫ b) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp 1 1 q b
  have : Smooth (q ≫ b) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular (Y : Scheme) := IsRegular.of_smooth (q ≫ b)
  have : (Y : Scheme).IsCohenMacaulay := inferInstance
  have hPB : IsPullback e q p j := IsPullback.of_hasPullback p j
  have hRel : Is.IsRelativeEffectiveCartier q := hI.comap_of_isPullback hPB
  have hSq : IsPullback (subschemeMap Is I e (I.le_map_comap e))
      (Is.subschemeι ≫ q) (I.subschemeι ≫ p) j :=
    I.isPullback_subschemeMap_comap _ hPB
  have hSurj : Surjective (Is.subschemeι ≫ q) := MorphismProperty.of_isPullback hSq inferInstance
  have hNonempty : Nonempty Is.subscheme := hSurj.surj.nonempty
  have : Flat (Is.subschemeι ≫ q) := hRel.flat
  refine ⟨hUInt, hBSmooth, inferInstance, hYSmooth, hRel, hNonempty, fun l ↦ ?_⟩
  have hGood : j (genericPoint (U t).toScheme) ∉ Z l :=
    (genericPoint_spec (U t).toScheme).mem_open_set_iff
      ((hZ l).isOpen_compl.preimage j.continuous) |>.mpr (by
        simpa only [Set.univ_inter, j] using (hDense l).nonempty)
  have hP : (((J l).comap e).comap Is.subschemeι).IsEffectiveCartier :=
    isEffectiveCartier_restricted_overlap_of_generic_avoidance hPB.w (hJ l)
      hRel.isEffectiveCartier hGood
  obtain ⟨x, hx⟩ := hP.dense_support_compl.nonempty
  have hx' : e (Is.subschemeι x) ∉ (J l).support := by
    change x ∉ ((((J l).comap e).comap Is.subschemeι).support : Set Is.subscheme) at hx
    simpa only [support_comap, Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe] using! hx
  have hEC : ((J l).comap e).IsEffectiveCartier :=
    (hJ l).comap_of_isIntegral e
      ((genericPoint_specializes (Is.subschemeι x)).mem_open
        ((J l).support.isClosed.isOpen_compl.preimage e.continuous) hx')
  exact ⟨hEC, hP⟩

#print axioms exists_common_polarized_curve_for_cartier_intersections

end
end GonalityDensity
