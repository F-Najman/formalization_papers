import DensityWeightedGeometricScaling
import DensityAtThreeIntersection

/-!
# Mixed Cartier intersection after a surface section

A polarized section of a higher-dimensional divisor can be reducible or nonreduced.
The surface sum below uses its actual finite intersections without an integrality
hypothesis on the cut divisor.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u v

noncomputable section

section Surface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k]

private theorem mixedLength_eq_restricted_length
    (I K : X.IdealSheafData) (y : I.subscheme) :
    stalkIntersectionLength I K (I.subschemeι y) =
      Module.length (I.subscheme.presheaf.stalk y)
        (I.subscheme.presheaf.stalk y ⧸ (K.comap I.subschemeι).stalkIdeal y) := by
  rw [stalkIntersectionLength, stalkIdeal_sup, sup_comm, stalkIdeal_comap,
    Ideal.length_quotient_map_of_surjective _ (I.subschemeι.stalkMap_surjective y),
    Scheme.Hom.ker_stalkMap_of_isClosedImmersion, I.ker_subschemeι]

/-- Two Cartier divisors meeting properly on a projective surface intersect with
the actual finite scheme's multiplicities, also for a nonintegral first divisor. -/
theorem classIntersectionNumber_eq_weightedLengths_of_cartier_intersection
    {I K : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (hK : K.IsEffectiveCartier)
    (hKI : (K.comap I.subschemeι).IsEffectiveCartier) :
    Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hK.toInvertibleSheaf)⁻¹ =
      ∑ᶠ y : I.subscheme, weightedSurfaceStalkOrder (k := k) I K y := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have : IsFinite ((K.comap I.subschemeι).subschemeι ≫ I.subscheme ↘ Spec (.of k)) :=
    hKI.isFinite_subschemeι_comp
  rw [classIntersectionNumber_eq_neg_eulerDegree_pullback_inv hI hdim, inv_inv,
    hK.pullback_mk_toInvertibleSheaf hKI, LineBundleClass.eulerDegree_mk,
    hKI.eulerDegree_toInvertibleSheaf k _ default, neg_neg,
    ← hKI.eulerDegree_inv_mk_toInvertibleSheaf k _ default,
    hKI.eulerDegree_inv_mk_toInvertibleSheaf_eq_finsum k _]
  apply finsum_congr
  intro y
  rw [weightedSurfaceStalkOrder, mixedLength_eq_restricted_length]

omit [X.IsProjectiveOver k] in
private theorem mixedLength_ne_top (I K : X.IdealSheafData)
    (hdim : topologicalKrullDim I.subscheme ≤ 1) [IsLocallyNoetherian I.subscheme]
    (hKI : (K.comap I.subschemeι).IsEffectiveCartier) (y : I.subscheme) :
    stalkIntersectionLength I K (I.subschemeι y) ≠ ⊤ := by
  let D := K.comap I.subschemeι
  by_cases hy : y ∈ D.support
  · have : IsLocallyArtinian D.subscheme := hKI.isLocallyArtinian_subscheme hdim
    obtain ⟨z, rfl⟩ : y ∈ Set.range D.subschemeι := by rwa [range_subschemeι]
    have hker := congrArg (fun L : X.IdealSheafData ↦
      L.stalkIdeal (I.subschemeι (D.subschemeι z))) I.ker_subschemeι
    rw [stalkIntersectionLength, stalkIdeal_sup, sup_comm, ← hker,
      ← length_stalk_subscheme_comap K I.subschemeι z]
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (X := D.subscheme)
      (TopologicalSpace.Opens.mem_top z)
    let := D.subscheme.presheaf.algebra_section_stalk ⟨z, hzV⟩
    have := hV.isLocalization_stalk ⟨z, hzV⟩
    have : IsArtinianRing Γ(D.subscheme, V) :=
      IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨V, hV⟩
    have : IsArtinianRing (D.subscheme.presheaf.stalk z) :=
      IsArtinianRing.localization_artinian (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl _
    exact Module.length_ne_top_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  · have htop : D.stalkIdeal y = ⊤ := by
      by_contra h
      exact hy ((D.mem_support_iff_stalkIdeal_ne_top y).mpr h)
    rw [mixedLength_eq_restricted_length, show K.comap I.subschemeι = D from rfl, htop]
    simp

omit [X.IsProjectiveOver k] in
private theorem support_of_weightedLength_ne_zero
    {I K : X.IdealSheafData} {y : I.subscheme}
    (h : weightedSurfaceStalkOrder (k := k) I K y ≠ 0) : I.subschemeι y ∈ K.support := by
  by_contra hnot
  have htop : K.stalkIdeal (I.subschemeι y) = ⊤ := by
    by_contra hne
    exact hnot ((K.mem_support_iff_stalkIdeal_ne_top _).mpr hne)
  exact h (by simp [weightedSurfaceStalkOrder, stalkIntersectionLength, stalkIdeal_sup, htop])

/-- Disjoint proper Cartier intersections contribute additively to the lower bound
on the mixed intersection. The first divisor may be reducible or nonreduced. -/
theorem sum_cartier_fiber_intersections_le_surface_mixed
    {I K : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (hK : K.IsEffectiveCartier)
    (hKI : (K.comap I.subschemeι).IsEffectiveCartier)
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData)
    (hJ : ∀ i, (J i).IsEffectiveCartier)
    (hJI : ∀ i ∈ s, ((J i).comap I.subschemeι).IsEffectiveCartier)
    {q : ℕ} (hq : 0 < q)
    (hcompat : ∀ i ∈ s, K.comap (J i).subschemeι = (I.comap (J i).subschemeι) ^ q)
    (hdisjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint ((J i).support : Set X) ((J j).support : Set X)) :
    (∑ i ∈ s, Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk (hJ i).toInvertibleSheaf)⁻¹) ≤
      Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hK.toInvertibleSheaf)⁻¹ := by
  classical
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian (I.subscheme ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have : IsFinite ((K.comap I.subschemeι).subschemeι ≫ I.subscheme ↘ Spec (.of k)) :=
    hKI.isFinite_subschemeι_comp
  let W := weightedSurfaceStalkOrder (k := k) I K
  let WJ := fun i ↦ weightedSurfaceStalkOrder (k := k) I (J i)
  have hsupport : (Function.support W).Finite := by
    refine (finite_support_length_stalkIdeal (K.comap I.subschemeι)
      (I.subscheme ↘ Spec (.of k))).subset ?_
    intro y hy hz
    exact hy (by simp [W, weightedSurfaceStalkOrder, mixedLength_eq_restricted_length, hz])
  have hbound (i) (hi : i ∈ s) (y : I.subscheme) : WJ i y ≤ W y := by
    unfold W WJ weightedSurfaceStalkOrder
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    exact_mod_cast ENat.toNat_le_toNat
      (mixed_stalkIntersectionLength_ge_fiber I K (J i) hq (hcompat i hi) (I.subschemeι y))
      (mixedLength_ne_top I K hdim hKI y)
  have hnonneg (L : X.IdealSheafData) (y : I.subscheme) :
      0 ≤ weightedSurfaceStalkOrder (k := k) I L y := by
    unfold weightedSurfaceStalkOrder
    positivity
  have hsum (y : I.subscheme) : ∑ i ∈ s, WJ i y ≤ W y := by
    by_cases hy : ∃ i ∈ s, WJ i y ≠ 0
    · obtain ⟨i, hi, hiy⟩ := hy
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact hbound i hi y
      · intro j hj hne
        by_contra hjy
        exact Set.disjoint_left.mp (hdisjoint j hj i hi hne)
          (support_of_weightedLength_ne_zero (k := k) hjy)
          (support_of_weightedLength_ne_zero (k := k) hiy)
    · have hz : ∀ i ∈ s, WJ i y = 0 := by simpa using hy
      rw [Finset.sum_eq_zero hz]
      exact hnonneg K y
  have hleft : (∑ i ∈ s, Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk (hJ i).toInvertibleSheaf)⁻¹) =
      ∑ i ∈ s, ∑ y ∈ hsupport.toFinset, WJ i y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [classIntersectionNumber_eq_weightedLengths_of_cartier_intersection hI hdim (hJ i) (hJI i hi)]
    refine finsum_eq_sum_of_support_subset (WJ i) (fun y hy ↦ ?_)
    apply hsupport.mem_toFinset.mpr
    exact ((lt_of_le_of_ne (hnonneg (J i) y) (Ne.symm hy)).trans_le (hbound i hi y)).ne'
  rw [hleft, Finset.sum_comm,
    classIntersectionNumber_eq_weightedLengths_of_cartier_intersection hI hdim hK hKI,
    finsum_eq_sum_of_support_subset W (fun _ hy ↦ hsupport.mem_toFinset.mpr hy)]
  exact Finset.sum_le_sum fun y _ ↦ hsum y

end Surface

section Restriction

/-- A power identity of Cartier ideals on a closed fiber persists after pulling the
fiber and the ideals back along an arbitrary scheme morphism. -/
theorem comap_fiber_power_eq {X Y : Scheme.{u}} (j : Y ⟶ X)
    (I K J : X.IdealSheafData) (q : ℕ)
    (he : K.comap J.subschemeι = (I.comap J.subschemeι) ^ q) :
    (K.comap j).comap (J.comap j).subschemeι =
      ((I.comap j).comap (J.comap j).subschemeι) ^ q := by
  let m := subschemeMap (J.comap j) J j (J.le_map_comap j)
  have h := (J.isPullback_comap_subschemeι j).w
  calc
    (K.comap j).comap (J.comap j).subschemeι = (K.comap J.subschemeι).comap m := by
      rw [← comap_comp, ← comap_comp, h]
    _ = ((I.comap j).comap (J.comap j).subschemeι) ^ q := by
      rw [he, comap_pow, ← comap_comp, ← h, comap_comp]

open Scheme

variable {K k : Type u} [Field K] [Field k] {C A B : Scheme.{u}}
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (b : B ⟶ Spec (.of K)) (i : B ⟶ pullback a g)
  (hi : i ≫ pullback.snd a g = b) (c : C ⟶ Spec (.of K))

local notation "Aₛ" => (pullback.snd a g)
local notation "Xₛ" => (pullback c Aₛ : Scheme)
local notation "Yₛ" => (pullback c b : Scheme)
local notation "jₛ" => (productGeometricCurveSection a g b i hi c)

variable [IsSeparated c]

local instance productOver {U V : Scheme.{u}} (l : U ⟶ Spec (.of K))
    (r : V ⟶ Spec (.of K)) : Scheme.Over (pullback l r : Scheme.{u}) (Spec (.of K)) :=
  ⟨pullback.fst l r ≫ l⟩

include hi in
/-- The fiber cut from the ambient product is precisely the fiber on the product
with the smaller second factor. -/
theorem ker_productFiber_comap_productGeometricCurveSection
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _) :
    (productFiber c Aₛ x hx).ker.comap jₛ = (productFiber c b x hx).ker := by
  rw [ker_productFiber_eq_comap c Aₛ x hx, ker_productFiber_eq_comap c b x hx,
    ← comap_comp]
  congr 1
  simp [productGeometricCurveSection]

variable [SmoothOfRelativeDimension 1 c] [Flat c] [Flat (pullback.snd a g)] [Flat b]
  [projectiveX : @Scheme.IsProjectiveOver K _ (pullback c (pullback.snd a g))
    (productOver c (pullback.snd a g))]
  [projectiveY : @Scheme.IsProjectiveOver K _ (pullback c b) (productOver c b)]

include hi in
/-- The weighted mixed intersection is at least the sum of the weighted
intersections with the distinct agreement fibers. All ideals describe actual
closed subschemes, and the divisor cut out on the surface need not be integral. -/
theorem sum_agreement_fiber_intersections_le_weighted_mixed
    (H : LineBundleClass (pullback a g)) (n : ℕ)
    (flag : HasPolarizedCartierFlag H i n)
    (hdim : topologicalKrullDim Yₛ ≤ 2)
    {I D : (Xₛ).IdealSheafData} (hI : I.IsEffectiveCartier) (hD : D.IsEffectiveCartier)
    (hIs : (I.comap jₛ).IsEffectiveCartier) (hDs : (D.comap jₛ).IsEffectiveCartier)
    (hdimIs : topologicalKrullDim (I.comap jₛ).subscheme ≤ 1)
    (hproper : ((D.comap jₛ).comap (I.comap jₛ).subschemeι).IsEffectiveCartier)
    {ι : Type v} (s : Finset ι) (x : ι → (Spec (.of K) ⟶ C))
    (hx : ∀ t, x t ≫ c = 𝟙 _)
    (hDistinct : ∀ t ∈ s, ∀ z ∈ s, t ≠ z →
      x t (IsLocalRing.closedPoint K) ≠ x z (IsLocalRing.closedPoint K))
    (hFiberProper : ∀ t ∈ s,
      ((productFiber c b (x t) (hx t)).ker.comap (I.comap jₛ).subschemeι).IsEffectiveCartier)
    {q : ℕ} (hq : 0 < q)
    (hPower : ∀ t ∈ s, let J := (productFiber c Aₛ (x t) (hx t)).ker
      D.comap J.subschemeι = (I.comap J.subschemeι) ^ q) :
    let Hₓ := LineBundleClass.pullback (pullback.snd c Aₛ) H
    let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    (∑ t ∈ s, @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ) projectiveX Hₓ Z
      (LineBundleClass.mk
        (isEffectiveCartier_ker_productFiber c Aₛ (x t) (hx t)).toInvertibleSheaf)⁻¹ n) ≤
    @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ) projectiveX Hₓ Z (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ n := by
  let j := jₛ
  let Hₓ := LineBundleClass.pullback (pullback.snd c Aₛ) H
  have : j.IsOver (Spec (.of K)) := ⟨by
    change j ≫ (pullback.fst c Aₛ ≫ c) = pullback.fst c b ≫ c
    simp [j, productGeometricCurveSection]⟩
  have hflag : HasPolarizedCartierFlag Hₓ j n :=
    flag.baseChange (pullback.snd c Aₛ) (isPullback_productGeometricCurveSection a g b i hi c).flip
  let J (t : ι) := (productFiber c Aₛ (x t) (hx t)).ker
  let Js (t : ι) := (productFiber c b (x t) (hx t)).ker
  have hJs (t : ι) : Js t = (J t).comap j :=
    (ker_productFiber_comap_productGeometricCurveSection a g b i hi c (x t) (hx t)).symm
  let hJ (t : ι) : (J t).IsEffectiveCartier :=
    isEffectiveCartier_ker_productFiber c Aₛ (x t) (hx t)
  let hJsCartier (t : ι) : (Js t).IsEffectiveCartier :=
    isEffectiveCartier_ker_productFiber c b (x t) (hx t)
  have hPower' (t : ι) (ht : t ∈ s) :
      (D.comap j).comap (Js t).subschemeι = ((I.comap j).comap (Js t).subschemeι) ^ q := by
    rw [hJs]
    exact comap_fiber_power_eq j I D (J t) q (hPower t ht)
  have hdisj (t : ι) (ht : t ∈ s) (z : ι) (hz : z ∈ s) (hne : t ≠ z) :
      Disjoint ((Js t).support : Set Yₛ) ((Js z).support : Set Yₛ) :=
    disjoint_productFiber_support_of_point_ne c b (x t) (x z) (hx t) (hx z)
      (IsLocalRing.closedPoint K) (hDistinct t ht z hz hne)
  have hsum := sum_cartier_fiber_intersections_le_surface_mixed (k := K)
    hIs hdimIs hDs hproper s Js hJsCartier hFiberProper hq hPower' hdisj
  have hclass (t : ι) :
      LineBundleClass.pullback j (LineBundleClass.mk (hJ t).toInvertibleSheaf)⁻¹ =
        (LineBundleClass.mk (hJsCartier t).toInvertibleSheaf)⁻¹ := by
    rw [LineBundleClass.pullback_inv, (hJ t).pullback_mk_toInvertibleSheaf
      (hJs t ▸ hJsCartier t), LineBundleClass.mk_toInvertibleSheaf_congr _ _ (hJs t).symm]
  have inline_I : LineBundleClass.pullback j (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      (LineBundleClass.mk hIs.toInvertibleSheaf)⁻¹ := by
    rw [LineBundleClass.pullback_inv, hI.pullback_mk_toInvertibleSheaf hIs]
  have inline_D : LineBundleClass.pullback j (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ =
      (LineBundleClass.mk hDs.toInvertibleSheaf)⁻¹ := by
    rw [LineBundleClass.pullback_inv, hD.pullback_mk_toInvertibleSheaf hDs]
  change (∑ t ∈ s, @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ) projectiveX Hₓ _ (LineBundleClass.mk (hJ t).toInvertibleSheaf)⁻¹ n)
    ≤ @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ) projectiveX Hₓ _ _ n
  simp only [← hflag.classIntersectionNumber_eq_weightedEuler hdim, inline_I, inline_D, hclass]
  exact hsum

variable [IsIntegral (pullback c b : Scheme.{u})] [Smooth (pullback.fst c b ≫ c)]

omit [Flat b] in
include hi in
/-- Each rational fiber has the weighted intersection of any degree-one class
pulled back from the first curve. -/
theorem weighted_intersection_rational_productFiber
    (H : LineBundleClass (pullback a g)) (n : ℕ)
    (flag : HasPolarizedCartierFlag H i n)
    (hdim : topologicalKrullDim Yₛ ≤ 2)
    (hcurve : @Scheme.IsCurveOver C K _ ⟨c⟩)
    (hCproj : @Scheme.IsProjectiveOver K _ C ⟨c⟩)
    (V : LineBundleClass C) (hV : @LineBundleClass.eulerDegree K _ C ⟨c⟩ V = 1)
    (L : LineBundleClass Xₛ) (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _) :
    let Hₓ := LineBundleClass.pullback (pullback.snd c Aₛ) H
    @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ) projectiveX Hₓ L
      (LineBundleClass.mk
        (isEffectiveCartier_ker_productFiber c Aₛ x hx).toInvertibleSheaf)⁻¹ n =
    @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ) projectiveX Hₓ L
      (LineBundleClass.pullback (pullback.fst c Aₛ) V) n := by
  let j := jₛ
  let Hₓ := LineBundleClass.pullback (pullback.snd c Aₛ) H
  let : C.Over (Spec (.of K)) := ⟨c⟩
  let : C.IsCurveOver K := hcurve
  let : C.IsProjectiveOver K := hCproj
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 c)
  have : Smooth (C ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth (Yₛ ↘ Spec (.of K)) := inferInstanceAs (Smooth (pullback.fst c b ≫ c))
  have : j.IsOver (Spec (.of K)) := ⟨by
    change j ≫ (pullback.fst c Aₛ ≫ c) = pullback.fst c b ≫ c
    simp [j, productGeometricCurveSection]⟩
  let f := pullback.fst c b
  have : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hflag : HasPolarizedCartierFlag Hₓ j n :=
    flag.baseChange (pullback.snd c Aₛ) (isPullback_productGeometricCurveSection a g b i hi c).flip
  have hpull (M : LineBundleClass C) :
      LineBundleClass.pullback j (LineBundleClass.pullback (pullback.fst c Aₛ) M) =
        LineBundleClass.pullback f M := by
    rw [LineBundleClass.pullback_comp]
    simp [j, productGeometricCurveSection, f]
  let PointClass := (LineBundleClass.mk
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := c)
      (s := x) hx).isEffectiveCartier.toInvertibleSheaf)⁻¹
  have hp : LineBundleClass.eulerDegree K PointClass = 1 :=
    eulerDegree_pointClass_eq_one x hx
  have hnum := numericallyEquivalent_pullback_of_curve_eulerDegree_eq (k := K)
    f hdim PointClass V (hp.trans hV.symm)
  change weightedEulerIntersectionNumber K Hₓ L _ n = weightedEulerIntersectionNumber K Hₓ L _ n
  rw [class_productFiber_eq_pullback c Aₛ x hx,
    ← hflag.classIntersectionNumber_eq_weightedEuler hdim,
    ← hflag.classIntersectionNumber_eq_weightedEuler hdim, hpull, hpull]
  exact hnum.classIntersectionNumber_left _

include hi in
/-- The weighted agreement estimate in the form S·(Z,V) ≤ (Z,u*Z).
The effective Cartier divisor D can be taken to be the mixed pullback divisor
when the ambient agreement fibers satisfy the Frobenius power identity. -/
theorem card_mul_intersection_le_weighted_mixed
    (H : LineBundleClass (pullback a g)) (n : ℕ)
    (flag : HasPolarizedCartierFlag H i n)
    (hdim : topologicalKrullDim Yₛ ≤ 2)
    (hcurve : @Scheme.IsCurveOver C K _ ⟨c⟩)
    (hCproj : @Scheme.IsProjectiveOver K _ C ⟨c⟩)
    (V : LineBundleClass C) (hV : @LineBundleClass.eulerDegree K _ C ⟨c⟩ V = 1)
    {I D : (Xₛ).IdealSheafData} (hI : I.IsEffectiveCartier) (hD : D.IsEffectiveCartier)
    (hIs : (I.comap jₛ).IsEffectiveCartier) (hDs : (D.comap jₛ).IsEffectiveCartier)
    (hdimIs : topologicalKrullDim (I.comap jₛ).subscheme ≤ 1)
    (hproper : ((D.comap jₛ).comap (I.comap jₛ).subschemeι).IsEffectiveCartier)
    {ι : Type v} (s : Finset ι) (x : ι → (Spec (.of K) ⟶ C))
    (hx : ∀ t, x t ≫ c = 𝟙 _)
    (hDistinct : ∀ t ∈ s, ∀ z ∈ s, t ≠ z →
      x t (IsLocalRing.closedPoint K) ≠ x z (IsLocalRing.closedPoint K))
    (hFiberProper : ∀ t ∈ s,
      ((productFiber c b (x t) (hx t)).ker.comap (I.comap jₛ).subschemeι).IsEffectiveCartier)
    {q : ℕ} (hq : 0 < q)
    (hPower : ∀ t ∈ s, let J := (productFiber c Aₛ (x t) (hx t)).ker
      D.comap J.subschemeι = (I.comap J.subschemeι) ^ q) :
    let Hₓ := LineBundleClass.pullback (pullback.snd c Aₛ) H
    let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    (s.card : ℤ) * @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ)
      projectiveX Hₓ Z (LineBundleClass.pullback (pullback.fst c Aₛ) V) n ≤
    @weightedEulerIntersectionNumber K _ Xₛ (productOver c Aₛ) projectiveX
      Hₓ Z (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ n := by
  have hs := sum_agreement_fiber_intersections_le_weighted_mixed a g b i hi c H n
    flag hdim hI hD hIs hDs hdimIs hproper s x hx hDistinct hFiberProper hq hPower
  have he (t : ι) := weighted_intersection_rational_productFiber a g b i hi c H n
    flag hdim hcurve hCproj V hV (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ (x t) (hx t)
  simpa only [he, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using hs

end Restriction

end

end GonalityDensity

#print axioms GonalityDensity.classIntersectionNumber_eq_weightedLengths_of_cartier_intersection
#print axioms GonalityDensity.sum_cartier_fiber_intersections_le_surface_mixed

#print axioms GonalityDensity.comap_fiber_power_eq
#print axioms GonalityDensity.sum_agreement_fiber_intersections_le_weighted_mixed

#print axioms GonalityDensity.weighted_intersection_rational_productFiber
#print axioms GonalityDensity.card_mul_intersection_le_weighted_mixed
