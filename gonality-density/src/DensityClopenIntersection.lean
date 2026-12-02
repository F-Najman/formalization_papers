import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-!
# Cartier intersection numbers on a finite clopen partition
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped Function

namespace GonalityDensity

universe u

noncomputable section

open Scheme

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  [Y.IsProjectiveOver K] {J : Type u} [Fintype J]

set_option backward.isDefEq.respectTransparency false in
/-- The Euler characteristic of a line-bundle class on a projective scheme
is the sum of its Euler characteristics on the members of a finite clopen partition. -/
theorem eulerCharBelow_lineBundleClass_eq_sum_clopen
    (U : J → Y.Opens) (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U))
    (P : LineBundleClass Y) (n : ℕ) :
    LineBundleClass.eulerCharBelow K P n =
      ∑ j, LineBundleClass.eulerCharBelow K (LineBundleClass.pullback (U j).ι P) n := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective P
  let e (j : J) := (Scheme.Modules.restrictFunctorIsoPullback (U j).ι).app L.obj
  have hfin (i : ℕ) (_ : i < n) (j : J) :
      FiniteDimensional K (Cohomology ((restrictFunctor (U j).ι).obj L.obj) i) := by
    have hj : IsClosedImmersion (U j).ι :=
      isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hcover hdisj j
    have hproj : (U j).toScheme.IsProjectiveOver K :=
      Scheme.IsProjectiveOver.of_isClosedImmersion K (U j).ι
    let M := (InvertibleSheaf.pullback (U j).ι).obj L
    have hM : FiniteDimensional K (Cohomology M.obj i) := inferInstance
    exact (finiteDimensional_cohomology_congr K (e j) i).mpr hM
  have he := eulerCharBelow_eq_sum_clopenCover U K hcover hdisj L.obj n hfin
  rw [LineBundleClass.eulerCharBelow_mk]
  refine he.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk]
  exact eulerCharBelow_congr K (e j) n

/-- The Cartier intersection of two global line-bundle classes is the sum of
the intersections of their restrictions to actual clopen subschemes. -/
theorem classIntersectionNumber_eq_sum_clopen
    (U : J → Y.Opens) (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U))
    (P Q : LineBundleClass Y) :
    Chow.classIntersectionNumber K Y P Q = ∑ j,
      Chow.classIntersectionNumber K (U j).toScheme
        (LineBundleClass.pullback (U j).ι P) (LineBundleClass.pullback (U j).ι Q) := by
  rw [Chow.classIntersectionNumber_eq]
  simp_rw [eulerCharBelow_lineBundleClass_eq_sum_clopen U hcover hdisj,
    Chow.classIntersectionNumber_eq, LineBundleClass.pullback_one,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp_rw [LineBundleClass.pullback_inv]

end

end GonalityDensity

#print axioms GonalityDensity.eulerCharBelow_lineBundleClass_eq_sum_clopen
#print axioms GonalityDensity.classIntersectionNumber_eq_sum_clopen
