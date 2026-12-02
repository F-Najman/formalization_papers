import DensityClopenIntersection
import DensitySmoothCurveClopenComponents
import DensityWeightedGeometricScaling
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Projection formula for disconnected polarized surface sections

A finite flat universal homeomorphism identifies the clopen partitions on
the two smooth surfaces. The intersection formula on integral surfaces
therefore gives the projection formula for the full sections of both flags.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function

namespace GonalityDensity

universe u

noncomputable section

open Scheme

set_option backward.isDefEq.respectTransparency false in
/-- The finite-flat projection formula for possibly disconnected smooth projective
surfaces over an algebraically closed field, when the map is a universal homeomorphism. -/
theorem classIntersectionNumber_pullback_of_smooth_universalHomeomorphism
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [X.IsProjectiveOver K] [Y.IsProjectiveOver K]
    [Smooth (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of K))]
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsFinite f] [Flat f]
    [IsUniversalHomeomorphism f] {q : ℕ} (hq : ∀ y, f.finrank y = q)
    (L D : LineBundleClass Y) :
    Chow.classIntersectionNumber K X (LineBundleClass.pullback f L)
      (LineBundleClass.pullback f D) =
        (q : ℤ) * Chow.classIntersectionNumber K Y L D := by
  obtain ⟨J, hJ, U, hcover, hdisj, hgeom⟩ := exists_finite_clopen_smooth_geometric_components
    (Y ↘ Spec (.of K)) (inferInstanceAs (Y.IsProjectiveOver K)) 2
  let V (i : J) := f ⁻¹ᵁ U i
  have hVcover : ⨆ i, V i = ⊤ := f.iSup_preimage_eq_top hcover
  have hVdisj : Pairwise (Disjoint on V) := f.pairwise_disjoint_preimage hdisj
  rw [classIntersectionNumber_eq_sum_clopen (K := K) V hVcover hVdisj,
    classIntersectionNumber_eq_sum_clopen (K := K) U hcover hdisj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let g := f ∣_ U i
  have hpb := (isPullback_morphismRestrict f (U i)).flip
  have : IsFinite g := MorphismProperty.of_isPullback hpb inferInstance
  have : Flat g := MorphismProperty.of_isPullback hpb inferInstance
  have : IsUniversalHomeomorphism g := MorphismProperty.of_isPullback hpb inferInstance
  have ho : g.IsOver (Spec (.of K)) := ⟨by
    change g ≫ (U i).ι ≫ (Y ↘ Spec (.of K)) = (V i).ι ≫ (X ↘ Spec (.of K))
    rw [← Category.assoc, ← hpb.w, Category.assoc, comp_over f]⟩
  have hqa (y : (U i).toScheme) : g.finrank y = q :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb y).trans (hq ((U i).ι y))
  obtain ⟨hInt, _, hSmooth, _⟩ := hgeom i
  have : SmoothOfRelativeDimension 2 ((U i).toScheme ↘ Spec (.of K)) := hSmooth
  have : Smooth ((U i).toScheme ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 2 _
  have : Smooth ((V i).toScheme ↘ Spec (.of K)) := by
    change Smooth ((V i).ι ≫ (X ↘ Spec (.of K)))
    infer_instance
  have : IsReduced (V i).toScheme := ((V i).toScheme ↘ Spec (.of K)).isReduced_of_smooth
  have : IrreducibleSpace (V i).toScheme :=
    (IsUniversalHomeomorphism.isHomeomorph g).homeomorph.irreducibleSpace_iff.mpr inferInstance
  have : IsIntegral (V i).toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsClosedImmersion (U i).ι :=
    isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hcover hdisj i
  have : IsClosedImmersion (V i).ι :=
    isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top V hVcover hVdisj i
  have : (U i).toScheme.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K (U i).ι
  have : (V i).toScheme.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K (V i).ι
  have hi := classIntersectionNumber_pullback_of_smooth (k := K) g hqa
    ((V i).ι.topologicalKrullDim_le.trans hX) ((U i).ι.topologicalKrullDim_le.trans hY)
    (LineBundleClass.pullback (U i).ι L) (LineBundleClass.pullback (U i).ι D)
  have hw : g ≫ (U i).ι = (V i).ι ≫ f := morphismRestrict_ι f (U i)
  simpa only [LineBundleClass.pullback_comp, hw] using hi

/-- The polarized projection formula over two disconnected flags, under a
finite flat universal homeomorphism of their actual surface sections. -/
theorem weightedEulerIntersectionNumber_pullback_of_smooth_sections
    {K : Type u} [Field K] [IsAlgClosed K] {A X Y : Scheme.{u}}
    [A.Over (Spec (.of K))] [A.IsProjectiveOver K]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [X.IsProjectiveOver K] [Y.IsProjectiveOver K]
    [Smooth (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of K))]
    {i : X ⟶ A} {j : Y ⟶ A} [i.IsOver (Spec (.of K))] [j.IsOver (Spec (.of K))]
    {H : LineBundleClass A} {n : ℕ} (fi : HasPolarizedCartierFlag H i n)
    (fj : HasPolarizedCartierFlag H j n)
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : A ⟶ A) (v : X ⟶ Y) [v.IsOver (Spec (.of K))] [IsFinite v] [Flat v]
    [IsUniversalHomeomorphism v] {q : ℕ} (hq : ∀ y, v.finrank y = q) (hcomm : i ≫ f = v ≫ j)
    (L D : LineBundleClass A) :
    weightedEulerIntersectionNumber K H (LineBundleClass.pullback f L)
      (LineBundleClass.pullback f D) n =
        (q : ℤ) * weightedEulerIntersectionNumber K H L D n := by
  rw [← fi.classIntersectionNumber_eq_weightedEuler hX,
    ← fj.classIntersectionNumber_eq_weightedEuler hY]
  have hp (M : LineBundleClass A) :
      LineBundleClass.pullback i (LineBundleClass.pullback f M) =
        LineBundleClass.pullback v (LineBundleClass.pullback j M) := by
    rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hcomm]
  rw [hp L, hp D]
  exact classIntersectionNumber_pullback_of_smooth_universalHomeomorphism hX hY v hq _ _

#print axioms classIntersectionNumber_pullback_of_smooth_universalHomeomorphism
#print axioms weightedEulerIntersectionNumber_pullback_of_smooth_sections

end
end GonalityDensity
