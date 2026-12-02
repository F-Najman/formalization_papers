import DensityDisconnectedSmoothHyperplane
import DensityPolynomialHyperplaneClass
import DensityWeightedIntersection
import TauCeti.Topology.KrullDimension.Basic

/-!
# Common polarized flags to a smooth projective curve
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj

namespace GonalityDensity

universe u v

noncomputable section

open Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Two Cartier flags polarized by the same class, pulled back to the intermediate
scheme for the second flag, concatenate. -/
def PolarizedCartierFlag.append {Y D B : Scheme.{u}} {H : LineBundleClass Y}
    {f : D ⟶ Y} {j : B ⟶ D} {n m : ℕ}
    (F : PolarizedCartierFlag H D f n)
    (G : PolarizedCartierFlag (LineBundleClass.pullback f H) B j m) :
    PolarizedCartierFlag H B (j ≫ f) (n + m) := by
  induction G with
  | base => simpa only [Category.id_comp, Nat.add_zero] using F
  | @cut B j m G I hI hclass ih =>
    have hc := hclass.trans (LineBundleClass.pullback_comp j f H)
    simpa only [Category.assoc, Nat.add_succ] using ih.cut I hI hc

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth nonempty projective embedding of pure relative dimension m + 1
admits a complete-intersection flag with its actual O(1) polarization, ending
in a nonempty smooth curve. At the same time every member of a prescribed
finite family of closed subsets of ambient dimension at most m has
zero-dimensional or empty inverse image on the curve. Intermediate smooth
schemes and the final curve are allowed to be disconnected. -/
theorem exists_common_polarized_smooth_curve_flag
    {K σ : Type u} [Field K] [Fintype σ] [DecidableEq σ] [PerfectField K] [Infinite K]
    {ι : Type v} [Finite ι] (m : ℕ)
    {Y : Scheme.{u}} [Nonempty Y]
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    [SmoothOfRelativeDimension (m + 1) (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K))]
    (Z : ι → Set Y) (hZ : ∀ l, IsClosed (Z l)) (hdim : ∀ l, topologicalKrullDim (Z l) ≤ m) :
    ∃ (B : Scheme.{u}) (j : B ⟶ Y), Nonempty B ∧
      SmoothOfRelativeDimension 1 (j ≫ f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)) ∧
      Nonempty (PolarizedCartierFlag
        (LineBundleClass.pullback f (LineBundleClass.mk (polynomialTwistingLine K σ)))
        B j m) ∧
      ∀ l, topologicalKrullDim ↥(j ⁻¹' Z l) ≤ 0 := by
  induction m generalizing Y with
  | zero =>
    refine ⟨Y, 𝟙 Y, inferInstance, ?_, ⟨.base⟩, fun l ↦ ?_⟩
    · simpa only [Category.id_comp] using
        (inferInstance : SmoothOfRelativeDimension 1
          (f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K)))
    · simpa using hdim l
  | succ m ih =>
    let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
    let c := Proj.toSpecCoeff 𝒜
    let L := LineBundleClass.mk (polynomialTwistingLine K σ)
    obtain ⟨a, -, hI, hNE, hDrop, -, hSmooth, -⟩ :=
      exists_common_nonempty_smooth_cartier_cut_disconnected f (m + 1) Z hZ 1 one_ne_zero
    let I := (polynomialLinearHyperplaneIdeal a).comap f
    let D := I.subscheme
    let i := I.subschemeι
    let f' := i ≫ f
    have hClosed : IsClosedImmersion f' := inferInstanceAs (IsClosedImmersion (I.subschemeι ≫ f))
    have hSmooth' : SmoothOfRelativeDimension (m + 1) (f' ≫ c) := by
      rw [show f' ≫ c = i ≫ f ≫ c from Category.assoc i f c]
      exact hSmooth
    let Z' (l : ι) : Set D := i ⁻¹' Z l
    have hZ' (l : ι) : IsClosed (Z' l) := (hZ l).preimage i.continuous
    have hdim' (l : ι) : topologicalKrullDim (Z' l) ≤ m := by
      by_cases hne : Nonempty (Z l)
      · have hEq :
            topologicalKrullDim (Z' l) =
              topologicalKrullDim ↥((Subtype.val : Z l → Y) ⁻¹' (I.support : Set Y)) := by
          rw [show Z' l = i ⁻¹' Z l from rfl,
            i.isClosedEmbedding.isEmbedding.topologicalKrullDim_preimage,
            show Set.range i = (I.support : Set Y) from I.range_subschemeι,
            (hZ l).isClosedEmbedding_subtypeVal.isEmbedding.topologicalKrullDim_preimage,
            Subtype.range_coe, Set.inter_comm]
        have hlt := (hEq.trans_lt (hDrop l hne)).trans_le (hdim l)
        have hle : topologicalKrullDim (Z' l) + 1 ≤ ((m + 1 : ℕ) : WithBot ℕ∞) :=
          ENat.WithBot.add_one_le_natCast_iff.mpr hlt
        exact (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
          (by simpa only [Nat.cast_add, Nat.cast_one] using hle)
      · have hE : IsEmpty (Z' l) := ⟨fun x ↦ hne ⟨⟨i x.val, x.property⟩⟩⟩
        exact (topologicalKrullDim_zero_of_discreteTopology _).trans (by positivity)
    obtain ⟨B, j, hNB, hBj, ⟨G⟩, hdimB⟩ := ih f' Z' hZ' hdim'
    have hclass : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
        LineBundleClass.pullback f L := polynomialLinearHyperplaneIdeal_pullback_class f a hI
    let F : PolarizedCartierFlag (LineBundleClass.pullback f L) D i 1 := by
      simpa only [Category.id_comp, Category.comp_id, Nat.zero_add] using
        (PolarizedCartierFlag.base (H := LineBundleClass.pullback f L)).cut I hI
          (by simpa only [LineBundleClass.pullback_id] using hclass)
    have hG : Nonempty (PolarizedCartierFlag (LineBundleClass.pullback f L) B (j ≫ i) (m + 1)) := by
      let G' : PolarizedCartierFlag (LineBundleClass.pullback i (LineBundleClass.pullback f L)) B j m :=
        (LineBundleClass.pullback_comp i f L).symm ▸ G
      exact ⟨by simpa only [Nat.one_add] using F.append G'⟩
    refine ⟨B, j ≫ i, hNB, ?_, hG, fun l ↦ ?_⟩
    · simpa only [f', Category.assoc] using hBj
    · have hpre : (j ≫ i) ⁻¹' Z l = j ⁻¹' Z' l := by
        ext x
        simp only [Set.mem_preimage, Scheme.Hom.comp_apply, Z']
      rw [hpre]
      exact hdimB l

end

end GonalityDensity

#print axioms GonalityDensity.PolarizedCartierFlag.append
#print axioms GonalityDensity.exists_common_polarized_smooth_curve_flag
