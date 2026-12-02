import DensityAtThreeIntersection
import DensitySliceProjective
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard

/-!
# Intersections with classes pulled back from a curve factor

On a product of smooth projective curves, intersection with a class pulled
back from the first factor is the degree of that class times the degree of
the other class along a rational fibre of the first projection.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

variable {k : Type u} [Field k] {C B : Scheme.{u}}
    [C.Over (Spec (.of k))] [B.Over (Spec (.of k))]
    [C.IsProjectiveOver k] [B.IsProjectiveOver k]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (B ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))] [GeometricallyConnected (B ↘ Spec (.of k))]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
local notation "b" => (B ↘ Spec (CommRingCat.of k))
local notation "Y" => (pullback c b : Scheme)
local notation "p" => pullback.fst c b
local notation "q" => pullback.snd c b

local instance productCurvesOver : (Y).Over (Spec (.of k)) := ⟨p ≫ c⟩
local instance productProjective : (Y).IsProjectiveOver k :=
  isProjectiveOver_product (R := k) (X := C) («Y» := B)

variable (x : Spec (.of k) ⟶ C) (hx : x ≫ (C ↘ Spec (.of k)) = 𝟙 _)

local notation "j" => (productFiber c b x hx)
private def pointClass : LineBundleClass C :=
  (LineBundleClass.mk
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (f := c) (s := x) hx).isEffectiveCartier.toInvertibleSheaf)⁻¹

local notation "P" => pointClass x hx

omit [GeometricallyConnected (C ↘ Spec (.of k))] in
include hx in
/-- Intersecting with the pulled-back class of a rational point computes the
Euler degree on the actual product fibre. -/
theorem classIntersectionNumber_productPoint_eq_fiber_degree (L : LineBundleClass Y) :
    Chow.classIntersectionNumber k Y L (LineBundleClass.pullback p P) =
      LineBundleClass.eulerDegree k (LineBundleClass.pullback j L) := by
  have hj : IsClosedImmersion j := productFiber_isClosedImmersion c b x hx
  let e : B ≅ (j).ker.subscheme := asIso (j).toImage
  have he : e.hom ≫ (j).ker.subschemeι = j := (j).toImage_imageι
  have : Smooth b := SmoothOfRelativeDimension.smooth 1 b
  have : GeometricallyIntegral b := inferInstance
  have : IsIntegral B := GeometricallyIntegral.isIntegral_of_subsingleton b
  have : IsIntegral (j).ker.subscheme := IsIntegral.of_isIso e.hom
  have hdimB : topologicalKrullDim B = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension b
  have hdim : topologicalKrullDim (j).ker.subscheme ≤ 1 :=
    e.inv.topologicalKrullDim_le.trans hdimB.le
  unfold pointClass
  rw [Chow.classIntersectionNumber_comm,
    ← class_productFiber_eq_pullback c b x hx,
    Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k _
      (isEffectiveCartier_ker_productFiber c b x hx) hdim, LineBundleClass.intersectionNumber_def]
  have heOver : e.hom ≫ ((j).ker.subscheme ↘ Spec (.of k)) = b := by
    change e.hom ≫ (j).ker.subschemeι ≫ p ≫ c = b
    rw [← Category.assoc, he]
    simp [productFiber, hx]
  rw [← LineBundleClass.eulerDegree_pullback_of_isIso e.hom heOver,
    LineBundleClass.pullback_comp, he]

include hx in
/-- Intersection against the first factor depends on its degree and the
degree of the given class on a rational fibre. -/
theorem classIntersectionNumber_pullback_curve_eq_mul_fiber_degree
    (V : LineBundleClass C) (L : LineBundleClass Y) :
    Chow.classIntersectionNumber k Y L (LineBundleClass.pullback p V) =
      LineBundleClass.eulerDegree k V *
        LineBundleClass.eulerDegree k (LineBundleClass.pullback j L) := by
  have hP : LineBundleClass.eulerDegree k P = 1 := eulerDegree_pointClass_eq_one x hx
  let m := LineBundleClass.eulerDegree k V
  have hcS : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have hpow : LineBundleClass.eulerDegree k (P ^ m) = LineBundleClass.eulerDegree k V := by
    rw [LineBundleClass.eulerDegree_zpow_of_isIntegral, hP, mul_one]
  obtain ⟨hYS, _, _, hYi, hYdim⟩ := product_geometric_curves_geometry c b
  have : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := hYS
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsIntegral Y := hYi
  have hp : (p).IsOver (Spec (.of k)) := ⟨rfl⟩
  have hnum := numericallyEquivalent_pullback_of_curve_eulerDegree_eq (k := k) p hYdim.le V
    (P ^ m) hpow.symm
  have (y : Y) : UniqueFactorizationMonoid ((Y).presheaf.stalk y) := by
    have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
    exact IsRegular.uniqueFactorizationMonoid_stalk y
      (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans hYdim.le))
  have hscale :
      Chow.classIntersectionNumber k Y L ((LineBundleClass.pullback p P) ^ m) =
        m * Chow.classIntersectionNumber k Y L (LineBundleClass.pullback p P) := by
    let F := Chow.classIntersectionForm k hYdim.le (Additive.ofMul L)
    have h := map_zsmul F m (Additive.ofMul (LineBundleClass.pullback p P))
    simpa only [F, ← ofMul_zpow, Chow.classIntersectionForm_apply, toMul_ofMul,
      zsmul_eq_mul, Int.cast_id] using h
  rw [hnum.classIntersectionNumber_left, LineBundleClass.pullback_zpow, hscale,
    classIntersectionNumber_productPoint_eq_fiber_degree x hx L]

include hx in
/-- The two factor classes intersect in the product of their degrees. -/
theorem classIntersectionNumber_product_factors
    (V : LineBundleClass C) (H : LineBundleClass B) :
    Chow.classIntersectionNumber k Y (LineBundleClass.pullback p V)
      (LineBundleClass.pullback q H) =
      LineBundleClass.eulerDegree k V * LineBundleClass.eulerDegree k H := by
  rw [Chow.classIntersectionNumber_comm,
    classIntersectionNumber_pullback_curve_eq_mul_fiber_degree x hx,
    LineBundleClass.pullback_comp]
  simp [productFiber]

include hx in
/-- Two line-bundle classes pulled back from the same factor have
intersection zero. -/
theorem classIntersectionNumber_product_same_factor (L V : LineBundleClass C) :
    Chow.classIntersectionNumber k Y (LineBundleClass.pullback p L)
      (LineBundleClass.pullback p V) = 0 := by
  rw [classIntersectionNumber_pullback_curve_eq_mul_fiber_degree x hx,
    LineBundleClass.pullback_comp]
  have hjp : j ≫ p = b ≫ x := by simp [productFiber]
  rw [hjp, ← LineBundleClass.pullback_comp]
  let : Subsingleton (LineBundleClass (Spec (.of k))) := LineBundleClass.subsingleton_spec (R := k)
  rw [Subsingleton.elim (LineBundleClass.pullback x L) 1, LineBundleClass.pullback_one,
    LineBundleClass.eulerDegree_one, mul_zero]

#print axioms classIntersectionNumber_productPoint_eq_fiber_degree
#print axioms classIntersectionNumber_pullback_curve_eq_mul_fiber_degree
#print axioms classIntersectionNumber_product_factors
#print axioms classIntersectionNumber_product_same_factor

end
end GonalityDensity
