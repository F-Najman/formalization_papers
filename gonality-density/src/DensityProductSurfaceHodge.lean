import DensityProductAmple
import DensityProductFieldFibreDegree
import DensityProductSecondCohomology
import DensityWeightedRealHodge
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Hodge nonpositivity for products of curves

A class of degree zero on both kinds of fibres has uniformly bounded even
cohomology under all powers. For second cohomology, twist by the fibre of
one projection until its restriction to fibres of the other projection
has degree above the canonical degree. This avoids finding a connected
hyperplane on the product surface.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme Scheme.Modules
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

set_option maxHeartbeats 1000000

private theorem second_cohomologyRank_le_of_finite_cartier_twists
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (M : LineBundleClass X) (N D : ℕ)
    (hN : lineBundleCohomologyRank k (M * ((LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹) ^ N) 2 = 0)
    (hD : ∀ n < N, lineBundleCohomologyRank k (LineBundleClass.pullback J.subschemeι
        (M * ((LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹) ^ (n + 1))) 1 ≤ D) :
    lineBundleCohomologyRank k M 2 ≤ N * D := by
  let H := (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹
  let a (i : ℕ) := lineBundleCohomologyRank k (M * H ^ i) 2
  have hstep (i : ℕ) (hi : i < N) : a i ≤ a (i + 1) + D := by
    have h := second_cohomologyRank_cartier_le k hJ (M * H ^ (i + 1))
    have he : (M * H ^ (i + 1)) * LineBundleClass.mk hJ.toInvertibleSheaf = M * H ^ i := by
      rw [pow_succ, mul_assoc, mul_assoc, show H * LineBundleClass.mk hJ.toInvertibleSheaf = 1
        from inv_mul_cancel _, mul_one]
    rw [he] at h
    exact h.trans (Nat.add_le_add_left (hD i hi) _)
  have ha (i : ℕ) (hi : i ≤ N) : a 0 ≤ a i + i * D := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hstep i (by omega)
      have hh := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have hLast : a N = 0 := hN
  have h := ha N le_rfl
  rw [hLast, zero_add] at h
  simpa only [a, pow_zero, mul_one] using h

variable {k : Type u} [Field k] {C B : Scheme.{u}}
  [C.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  [C.IsProjectiveOver k] [B.IsProjectiveOver k]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (B ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]
  [GeometricallyConnected (B ↘ Spec (.of k))]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
local notation "b" => (B ↘ Spec (CommRingCat.of k))
local notation "Prod" => (pullback c b : Scheme)
local notation "p" => pullback.fst c b
local notation "q" => pullback.snd c b

local instance productHodgeOver : (Prod).Over (Spec (.of k)) := ⟨p ≫ c⟩
local instance productHodgeProjective : (Prod).IsProjectiveOver k :=
  isProjectiveOver_product (R := k) (X := C) («Y» := B)

private theorem exists_ample_class_of_projective {W : Scheme.{u}}
    [W.Over (Spec (.of k))] [W.IsProjectiveOver k] :
    ∃ A : LineBundleClass W, A.IsAmple := by
  obtain ⟨M, _, _, _, j, hj, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := W)
  exact ⟨_, (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k M
    (by decide : 0 < (1 : ℕ))).pullback j⟩

variable (x : Spec (.of k) ⟶ C) (hx : x ≫ (C ↘ Spec (.of k)) = 𝟙 _)
  (y : Spec (.of k) ⟶ B) (hy : y ≫ (B ↘ Spec (.of k)) = 𝟙 _)

local notation "jC" => (productFiber b c y hy ≫ Iso.hom (pullbackSymmetry b c))
local notation "jB" => productFiber c b x hx
local notation "pointIdeal" => Scheme.Hom.ker (productFiber c b x hx)
local notation "pointCartier" => isEffectiveCartier_ker_productFiber c b x hx
local notation "pointClass" =>
  (LineBundleClass.mk (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf pointCartier))⁻¹

omit [C.IsProjectiveOver k] [B.IsProjectiveOver k]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (B ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] [GeometricallyConnected (B ↘ Spec (.of k))] in
include hy in
private theorem isPullback_second_product_section : IsPullback jC c q y := by
  exact (isPullback_productFiber b c y hy).of_iso (Iso.refl _) (pullbackSymmetry b c)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

include hx hy in
set_option backward.isDefEq.respectTransparency false in
private theorem second_cohomologyRank_product_zero_after_point_twist
    (M : LineBundleClass Prod) (hM : LineBundleClass.eulerDegree k (LineBundleClass.pullback jC M) = 0)
    (N : ℕ) (hN : 2 * (lineBundleCohomologyRank k (1 : LineBundleClass C) 1 : ℤ) - 2 < N) :
    lineBundleCohomologyRank k (M * pointClass ^ N) 2 = 0 := by
  let H := (LineBundleClass.mk
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (f := c) (s := x) hx).isEffectiveCartier.toInvertibleSheaf)⁻¹
  have hV : pointClass = LineBundleClass.pullback p H := class_productFiber_eq_pullback c b x hx
  have hH : LineBundleClass.eulerDegree k H = 1 := eulerDegree_pointClass_eq_one x hx
  have hjCp : jC ≫ p = 𝟙 C := by simp [productFiber]
  have hpr (A : LineBundleClass C) :
      LineBundleClass.pullback jC (LineBundleClass.pullback p A) = A := by
    rw [LineBundleClass.pullback_comp, hjCp, LineBundleClass.pullback_id]
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : Smooth b := SmoothOfRelativeDimension.smooth 1 b
  have : GeometricallyIntegral b := inferInstance
  have : IsIntegral B := GeometricallyIntegral.isIntegral_of_subsingleton b
  have : Nonempty B := ⟨y (IsLocalRing.closedPoint k)⟩
  have hC : topologicalKrullDim C = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension c
  have hB : topologicalKrullDim B = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension b
  have hDeg : LineBundleClass.eulerDegree k (LineBundleClass.pullback jC (M * pointClass ^ N)) = N := by
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_pow, hV, hpr,
      LineBundleClass.eulerDegree_mul_of_isIntegral, LineBundleClass.eulerDegree_pow_of_isIntegral,
      hM, hH, zero_add, mul_one]
  obtain ⟨E, hE⟩ := LineBundleClass.mk_surjective (M * pointClass ^ N)
  rw [← hE, lineBundleCohomologyRank_mk]
  suffices h₂ : Subsingleton (Cohomology E.obj 2) by
    rw [Module.finrank_zero_of_subsingleton]
  apply subsingleton_cohomology_two_of_fibrewise_one_product hC.le hB.le E.obj
  intro F _ Y z j r J
  let : Y.Over (Spec (.of F)) := ⟨r⟩
  let α := Spec.preimage (z ≫ b)
  let : Algebra k F := α.hom.toAlgebra
  have hz : z ≫ b = Spec.algebraMap k F := (Spec.map_preimage _).symm
  have hbase : IsPullback (j ≫ p) r c (Spec.algebraMap k F) :=
    hz ▸ J.paste_horiz (IsPullback.of_hasPullback c b)
  have : IsProper (Y ↘ Spec (.of F)) := MorphismProperty.of_isPullback hbase inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback hbase inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of F)) := MorphismProperty.of_isPullback hbase inferInstance
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
  have hbase' : IsPullback (j ≫ p) (Y ↘ Spec (.of F)) c
      (Spec.map (CommRingCat.ofHom (algebraMap k F))) := hbase
  have hgenus := finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth
    (k := k) (K := F) hbase'
  let E' := (InvertibleSheaf.pullback j).obj E
  change Subsingleton (Cohomology E'.obj 1)
  apply E'.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree (k := F)
  rw [hgenus, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, hE,
    eulerDegree_fieldValued_productFibres_eq z y j jC J (isPullback_second_product_section y hy),
    hDeg]
  simpa only [← LineBundleClass.mk_trivial, lineBundleCohomologyRank_mk] using hN

include hx hy in
set_option backward.isDefEq.respectTransparency false in
/-- On a product of smooth projective curves, an integral line-bundle class
with degree zero on the fibres of both projections has nonpositive square. -/
theorem product_surface_self_intersection_nonpos_of_fibre_degrees
    (L : LineBundleClass Prod)
    (hC : LineBundleClass.eulerDegree k (LineBundleClass.pullback jC L) = 0)
    (hB : LineBundleClass.eulerDegree k (LineBundleClass.pullback jB L) = 0) :
    Chow.classIntersectionNumber k Prod L L ≤ 0 := by
  obtain ⟨hXS, _, _, hXi, hdim⟩ := product_geometric_curves_geometry c b
  have : SmoothOfRelativeDimension 2 (Prod ↘ Spec (.of k)) := hXS
  have : Smooth (Prod ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsNoetherian Prod := isNoetherian_of_finiteType (Prod ↘ Spec (.of k))
  have : IsRegular Prod := IsRegular.of_smooth (Prod ↘ Spec (.of k))
  have : ∀ z : Prod, UniqueFactorizationMonoid ((Prod).presheaf.stalk z) := fun z ↦
    IsRegular.uniqueFactorizationMonoid_stalk z
      (WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim z).trans hdim.le))
  have : IsNormalScheme Prod := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : Smooth b := SmoothOfRelativeDimension.smooth 1 b
  have : GeometricallyIntegral b := inferInstance
  have : IsIntegral B := GeometricallyIntegral.isIntegral_of_subsingleton b
  have : CompactSpace Prod := QuasiCompact.compactSpace_of_compactSpace (Prod ↘ Spec (.of k))
  obtain ⟨A, hA⟩ := exists_ample_class_of_projective (k := k) (W := C)
  obtain ⟨D, hD⟩ := exists_ample_class_of_projective (k := k) (W := B)
  let T := LineBundleClass.pullback p A * LineBundleClass.pullback q D
  have hT : T.IsAmple := isAmple_external_product c b hA hD
  have hL : Chow.classIntersectionNumber k Prod L T = 0 := by
    rw [show T = _ from rfl, Chow.classIntersectionNumber_mul_right k hdim.le,
      classIntersectionNumber_pullback_curve_eq_mul_fiber_degree x hx,
      classIntersectionNumber_pullback_second_curve_eq_mul_fiber_degree y hy, hC, hB]
    simp
  let j := jB
  let J := pointIdeal
  let hJ := pointCartier
  have : IsClosedImmersion j := productFiber_isClosedImmersion c b x hx
  let E : B ≅ J.subscheme := asIso j.toImage
  have hE : E.hom ≫ J.subschemeι = j := j.toImage_imageι
  let d := J.subschemeι ≫ (Prod ↘ Spec (.of k))
  let : J.subscheme.Over (Spec (.of k)) := ⟨d⟩
  let : J.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  have heOver : E.hom ≫ d = b := by
    change E.hom ≫ J.subschemeι ≫ p ≫ c = b
    rw [← Category.assoc, hE]
    simp [j, productFiber, hx]
  have heInvOver : E.inv ≫ b = d :=
    (congrArg (E.inv ≫ ·) heOver.symm).trans (Iso.inv_hom_id_assoc E d)
  have : SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k)) := by
    change SmoothOfRelativeDimension 1 d
    rw [← heInvOver]
    exact AlgebraicGeometry.smoothOfRelativeDimension_comp 0 1 E.inv b
  have : GeometricallyConnected (J.subscheme ↘ Spec (.of k)) := by
    change GeometricallyConnected d
    rw [← heInvOver]
    infer_instance
  have : IsIntegral J.subscheme := IsIntegral.of_isIso E.hom
  have hBdegree (M : LineBundleClass Prod) :
      LineBundleClass.eulerDegree k (LineBundleClass.pullback J.subschemeι M) =
        LineBundleClass.eulerDegree k (LineBundleClass.pullback j M) := by
    rw [← LineBundleClass.eulerDegree_pullback_of_isIso E.hom heOver,
      LineBundleClass.pullback_comp, hE]
  let dB := LineBundleClass.pullback E.inv D
  have hBdim : topologicalKrullDim B = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension b
  have : B.IsCurveOver k := ⟨hBdim⟩
  have : Nontrivial B := Scheme.IsCurveOver.nontrivial k B
  have hDB : 0 < LineBundleClass.eulerDegree k dB := by
    change 0 < LineBundleClass.eulerDegree k (LineBundleClass.pullback E.inv D)
    rw [LineBundleClass.eulerDegree_pullback_of_isIso E.inv heInvOver]
    exact hD.eulerDegree_pos k
  obtain ⟨D₁, hD₁⟩ := exists_bound_curve_first_cohomologyRank_of_eulerDegree_nonneg k dB hDB
  let N := 2 * lineBundleCohomologyRank k (1 : LineBundleClass C) 1 + 1
  let h₀ := Module.finrank k (Cohomology (InvertibleSheaf.trivial Prod).obj 0)
  have hVzero : LineBundleClass.pullback j pointClass = 1 := by
    rw [class_productFiber_eq_pullback c b x hx, LineBundleClass.pullback_comp,
      show j ≫ p = b ≫ x by simp [j, productFiber], ← LineBundleClass.pullback_comp,
      Subsingleton.elim (LineBundleClass.pullback x _) (1 : LineBundleClass (Spec (.of k))),
      LineBundleClass.pullback_one]
  apply surface_self_intersection_nonpos_of_cohomology_bound k hdim.le L
  refine ⟨h₀ + N * D₁, fun n K hK ↦ ?_⟩
  have hOrth : Chow.classIntersectionNumber k Prod (LineBundleClass.mk K) T = 0 := by
    rw [hK]
    let P := (Chow.classIntersectionForm k hdim.le).flip (Additive.ofMul T)
    change P (n • Additive.ofMul L) = 0
    rw [map_zsmul, show P (Additive.ofMul L) = 0 from hL, smul_zero]
  have hb0 := finrank_cohomology_zero_le_of_intersection_zero k hdim.le hdim T hT K hOrth
  have hp0 : LineBundleClass.eulerDegree k (LineBundleClass.pullback jC (L ^ n)) = 0 := by
    rw [LineBundleClass.pullback_zpow, LineBundleClass.eulerDegree_zpow_of_isIntegral,
      hC, mul_zero]
  have hpN : 2 * (lineBundleCohomologyRank k (1 : LineBundleClass C) 1 : ℤ) - 2 < N := by
    dsimp [N]
    omega
  have h₂ := second_cohomologyRank_le_of_finite_cartier_twists hJ (L ^ n)
    N D₁ (second_cohomologyRank_product_zero_after_point_twist x hx y hy _ hp0 N hpN)
    (fun m _ ↦ hD₁ _ (by
      rw [hBdegree, LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow,
        LineBundleClass.pullback_pow, hVzero, one_pow, mul_one,
        LineBundleClass.eulerDegree_zpow_of_isIntegral,
        show LineBundleClass.eulerDegree k (LineBundleClass.pullback j L) = 0 from hB, mul_zero]))
  rw [← hK, lineBundleCohomologyRank_mk] at h₂
  exact Nat.add_le_add hb0 h₂

/-- For an integral bilinear form, nonpositivity on the common orthogonal
complement of an isotropic pair extends to real scalars. -/
theorem real_nonpos_common_orthogonal_of_integral
    {V₀ : Type*} [AddCommGroup V₀] (F : LinearMap.BilinForm ℤ V₀) (hF : F.IsSymm)
    (v h : V₀) (hv : F v v = 0) (hh : F h h = 0) (hvh : 0 < F v h)
    (hNon : ∀ m : V₀, F m v = 0 → F m h = 0 → F m m ≤ 0)
    (m : ℝ ⊗[ℤ] V₀)
    (hmv : F.baseChange ℝ m ((1 : ℝ) ⊗ₜ[ℤ] v) = 0)
    (hmh : F.baseChange ℝ m ((1 : ℝ) ⊗ₜ[ℤ] h) = 0) :
    F.baseChange ℝ m m ≤ 0 := by
  have hvh' : F h v = F v h := hF.eq h v
  have hPos : 0 < F (v + h) (v + h) := by
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hv, hh, hvh']
    linarith
  have hOrth : F.baseChange ℝ m ((1 : ℝ) ⊗ₜ[ℤ] (v + h)) = 0 := by
    rw [TensorProduct.tmul_add, LinearMap.BilinForm.add_right, hmv, hmh, add_zero]
  apply bilinForm_real_nonpos_orthogonal_of_integral F hF (v + h) hPos _ m hOrth
  intro u hu
  let cross := F v h
  let w := cross • u - F u h • v - F u v • h
  have hu' : F u h = -F u v := by
    rw [LinearMap.BilinForm.add_right] at hu
    linarith
  have hwv : F w v = 0 := by
    simp only [w, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left,
      hv, hvh', cross]
    ring
  have hwh : F w h = 0 := by
    simp only [w, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left,
      hh, cross]
    ring
  have hsq := hNon w hwv hwh
  have hpoly : F w w = cross ^ 2 * F u u + 2 * cross * (F u v) ^ 2 := by
    simp only [w, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      hF.eq v u, hF.eq h u, hv, hh, hvh', hu', cross]
    ring
  rw [hpoly] at hsq
  by_contra! hp
  exact (not_lt_of_ge hsq) (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hvh) hp)
    (mul_nonneg (by change 0 ≤ 2 * F v h; positivity) (sq_nonneg _)))

include hx hy in
set_option backward.isDefEq.respectTransparency false in
/-- The real product-surface pairing is nonpositive on the common orthogonal
complement of the pullbacks of positive-degree classes from the two curves. -/
theorem realSurface_hodge_nonpos_of_product_fibre_classes
    (hdim : topologicalKrullDim Prod ≤ 2) [IsIntegral Prod]
    [∀ z : Prod, UniqueFactorizationMonoid ((Prod).presheaf.stalk z)]
    (T : LineBundleClass C) (H : LineBundleClass B)
    (hT : 0 < LineBundleClass.eulerDegree k T) (hH : 0 < LineBundleClass.eulerDegree k H)
    (P : RealPicard Prod)
    (hPT : realSurfaceIntersectionForm (k := k) hdim P
      (realPicardClass (LineBundleClass.pullback p T)) = 0)
    (hPH : realSurfaceIntersectionForm (k := k) hdim P
      (realPicardClass (LineBundleClass.pullback q H)) = 0) :
    realSurfaceIntersectionForm (k := k) hdim P P ≤ 0 := by
  let F := Chow.classIntersectionForm k hdim
  let U := Additive.ofMul (LineBundleClass.pullback p T)
  let V₁ := Additive.ofMul (LineBundleClass.pullback q H)
  have hUp : LineBundleClass.pullback jB (LineBundleClass.pullback p T) = 1 := by
    rw [LineBundleClass.pullback_comp, show jB ≫ p = b ≫ x by simp [productFiber],
      ← LineBundleClass.pullback_comp,
      Subsingleton.elim (LineBundleClass.pullback x _) (1 : LineBundleClass (Spec (.of k))),
      LineBundleClass.pullback_one]
  have hVq : LineBundleClass.pullback jC (LineBundleClass.pullback q H) = 1 := by
    rw [LineBundleClass.pullback_comp, show jC ≫ q = c ≫ y by simp [productFiber],
      ← LineBundleClass.pullback_comp,
      Subsingleton.elim (LineBundleClass.pullback y _) (1 : LineBundleClass (Spec (.of k))),
      LineBundleClass.pullback_one]
  have hUVclass : LineBundleClass.pullback jC (LineBundleClass.pullback p T) = T := by
    rw [LineBundleClass.pullback_comp, show jC ≫ p = 𝟙 C by simp [productFiber],
      LineBundleClass.pullback_id]
  have hUU : F U U = 0 := by
    change Chow.classIntersectionNumber k Prod (LineBundleClass.pullback p T) (LineBundleClass.pullback p T) = _
    rw [classIntersectionNumber_pullback_curve_eq_mul_fiber_degree x hx, hUp,
      LineBundleClass.eulerDegree_one, mul_zero]
  have hVV : F V₁ V₁ = 0 := by
    change Chow.classIntersectionNumber k Prod (LineBundleClass.pullback q H) (LineBundleClass.pullback q H) = _
    rw [classIntersectionNumber_pullback_second_curve_eq_mul_fiber_degree y hy, hVq,
      LineBundleClass.eulerDegree_one, mul_zero]
  have hUV : 0 < F U V₁ := by
    change _ < Chow.classIntersectionNumber k Prod (LineBundleClass.pullback p T)
      (LineBundleClass.pullback q H)
    rw [classIntersectionNumber_pullback_second_curve_eq_mul_fiber_degree y hy, hUVclass]
    exact mul_pos hH hT
  apply real_nonpos_common_orthogonal_of_integral F
    (Chow.classIntersectionForm_isSymm k hdim) U V₁ hUU hVV hUV _ P hPT hPH
  intro M hMU hMV
  let L := Additive.toMul M
  change Chow.classIntersectionNumber k Prod L (LineBundleClass.pullback p T) = 0 at hMU
  change Chow.classIntersectionNumber k Prod L (LineBundleClass.pullback q H) = 0 at hMV
  rw [classIntersectionNumber_pullback_curve_eq_mul_fiber_degree x hx] at hMU
  rw [classIntersectionNumber_pullback_second_curve_eq_mul_fiber_degree y hy] at hMV
  exact product_surface_self_intersection_nonpos_of_fibre_degrees x hx y hy L
    ((mul_eq_zero.mp hMV).resolve_left hH.ne') ((mul_eq_zero.mp hMU).resolve_left hT.ne')

#print axioms product_surface_self_intersection_nonpos_of_fibre_degrees
#print axioms realSurface_hodge_nonpos_of_product_fibre_classes

end
end GonalityDensity

