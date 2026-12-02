import DensityWeightedMixed
import DensityProductFiberDegree

/-!
# The mixed intersection on each geometric product surface

The fibre intersection is the length of the proper Cartier cut, with
the residue degrees included. For a product of two curves all rational
fibres of the first projection have the same intersection with a fixed
line-bundle class. The mixed bound therefore multiplies that number by
the number of distinct agreement points.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u v

noncomputable section

open Scheme Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency false in
/-- Proper intersection of effective Cartier divisors on a projective surface
is the finite degree of the scheme-theoretic intersection. -/
theorem classIntersectionNumber_eq_finrank_cartier_overlap
    {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    {I J : Y.IdealSheafData} (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hD : topologicalKrullDim I.subscheme ≤ 1) (hP : (J.comap I.subschemeι).IsEffectiveCartier) :
    Chow.classIntersectionNumber K Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      (((J.comap I.subschemeι).subschemeι ≫ I.subschemeι ≫ Y ↘ Spec (.of K)).finrank
        (IsLocalRing.closedPoint K) : ℤ) := by
  have : I.subscheme.IsProjectiveOver K :=
    Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have hC : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr hD
  have : IsFinite ((J.comap I.subschemeι).subschemeι ≫ (I.subscheme ↘ Spec (.of K))) :=
    hP.isFinite_subschemeι_comp
  rw [classIntersectionNumber_eq_neg_eulerDegree_pullback_inv hI hD, inv_inv,
    hJ.pullback_mk_toInvertibleSheaf hP, LineBundleClass.eulerDegree_mk,
    hP.eulerDegree_toInvertibleSheaf K _ (IsLocalRing.closedPoint K), neg_neg]
  rfl

/-- A nonempty proper Cartier intersection has strictly positive degree. -/
theorem classIntersectionNumber_pos_of_nonempty_cartier_overlap
    {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    {I J : Y.IdealSheafData} (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hD : topologicalKrullDim I.subscheme ≤ 1) (hP : (J.comap I.subschemeι).IsEffectiveCartier)
    [Nonempty (J.comap I.subschemeι).subscheme] :
    0 < Chow.classIntersectionNumber K Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ := by
  let f := (J.comap I.subschemeι).subschemeι ≫ I.subschemeι ≫ Y ↘ Spec (.of K)
  have : I.subscheme.IsProjectiveOver K :=
    Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have : RelativeDimensionLE 1 (I.subschemeι ≫ Y ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr hD
  have : IsFinite f := hP.isFinite_subschemeι_comp
  have : Flat f := inferInstanceAs (Flat ((J.comap I.subschemeι).subschemeι ≫ I.subschemeι ≫ Y ↘ Spec (.of K)))
  obtain ⟨z⟩ := ‹Nonempty (J.comap I.subschemeι).subscheme›
  rw [classIntersectionNumber_eq_finrank_cartier_overlap hI hJ hD hP]
  change 0 < (f.finrank (IsLocalRing.closedPoint K) : ℤ)
  rw [← Subsingleton.elim (f z) (IsLocalRing.closedPoint K)]
  exact_mod_cast (f.one_le_finrank_map z : 1 ≤ f.finrank (f z))

section Product

variable {K : Type u} [Field K] {C B : Scheme.{u}}
  [C.Over (Spec (.of K))] [B.Over (Spec (.of K))]
  [C.IsProjectiveOver K] [B.IsProjectiveOver K]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (B ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))] [GeometricallyConnected (B ↘ Spec (.of K))]

local notation "c" => (C ↘ Spec (CommRingCat.of K))
local notation "b" => (B ↘ Spec (CommRingCat.of K))
local notation "Y" => (pullback c b : Scheme)
local notation "p" => pullback.fst c b

local instance slicedProductOver : (Y).Over (Spec (.of K)) := ⟨p ≫ c⟩
local instance slicedProductProjective : (Y).IsProjectiveOver K :=
  isProjectiveOver_product (R := K) (X := C) («Y» := B)

set_option backward.isDefEq.respectTransparency false in
/-- The exact mixed inequality on a product surface, with the multiplicities
of a possibly nonreduced first divisor retained. -/
theorem card_mul_intersection_le_product_surface_mixed
    {I D : (Y).IdealSheafData} (hI : I.IsEffectiveCartier)
    (hDim : topologicalKrullDim I.subscheme ≤ 1) (hD : D.IsEffectiveCartier)
    (hP : (D.comap I.subschemeι).IsEffectiveCartier)
    {ι : Type v} (s : Finset ι) (x : ι → (Spec (.of K) ⟶ C))
    (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ s, ∀ t ∈ s, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (hFibre : ∀ l ∈ s, ((productFiber c b (x l) (hx l)).ker.comap I.subschemeι).IsEffectiveCartier)
    {q : ℕ} (hq : 0 < q)
    (hPower : ∀ l ∈ s, let F := (productFiber c b (x l) (hx l)).ker
      D.comap F.subschemeι = (I.comap F.subschemeι) ^ q)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1) :
    let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    (s.card : ℤ) * Chow.classIntersectionNumber K Y Z (LineBundleClass.pullback p V) ≤
      Chow.classIntersectionNumber K Y Z (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ := by
  let F (l : ι) := (productFiber c b (x l) (hx l)).ker
  let hF (l : ι) := isEffectiveCartier_ker_productFiber c b (x l) (hx l)
  let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  have hDisj (l) (hl : l ∈ s) (t) (ht : t ∈ s) (hne : l ≠ t) :
      Disjoint ((F l).support : Set Y) ((F t).support : Set Y) :=
    disjoint_productFiber_support_of_point_ne c b (x l) (x t) (hx l) (hx t)
      (IsLocalRing.closedPoint K) (hDistinct l hl t ht hne)
  have hSum := sum_cartier_fiber_intersections_le_surface_mixed (k := K) hI hDim hD hP
    s F hF hFibre hq hPower hDisj
  have hValue (l : ι) :
      Chow.classIntersectionNumber K Y Z (LineBundleClass.mk (hF l).toInvertibleSheaf)⁻¹ =
        Chow.classIntersectionNumber K Y Z (LineBundleClass.pullback p V) := by
    let P := (LineBundleClass.mk
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        (f := c) (s := x l) (hx l)).isEffectiveCartier.toInvertibleSheaf)⁻¹
    have hClass : (LineBundleClass.mk (hF l).toInvertibleSheaf)⁻¹ =
        LineBundleClass.pullback p P := class_productFiber_eq_pullback c b (x l) (hx l)
    have hPdeg : LineBundleClass.eulerDegree K P = 1 := eulerDegree_pointClass_eq_one (x l) (hx l)
    rw [hClass, classIntersectionNumber_pullback_curve_eq_mul_fiber_degree (x l) (hx l) P,
      classIntersectionNumber_pullback_curve_eq_mul_fiber_degree (x l) (hx l) V, hPdeg, hV]
  change (∑ l ∈ s, Chow.classIntersectionNumber K Y Z (LineBundleClass.mk (hF l).toInvertibleSheaf)⁻¹)
    ≤ _ at hSum
  simpa only [hValue, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using hSum

end Product

#print axioms classIntersectionNumber_eq_finrank_cartier_overlap
#print axioms classIntersectionNumber_pos_of_nonempty_cartier_overlap
#print axioms card_mul_intersection_le_product_surface_mixed

end
end GonalityDensity
