import DensityOpenCartierOverlap
import DensityVerticalFlagOverlap
import DensitySlicedMixedInequality

/-!
# The height and the agreement lower bound on a common product slice

The height uses an actual rational vertical fibre, and the agreement
estimate sums finite intersections on the actual clopen product surfaces.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function

namespace GonalityDensity

universe u v

noncomputable section

open Scheme Scheme.IdealSheafData

variable {k K : Type u} [Field k] [Field K] {A B C : Scheme.{u}}
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  [C.Over (Spec (.of K))] (b : B ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 b]
  (i : B ⟶ pullback a g) (hi : i ≫ pullback.snd a g = b)

local notation "c" => (C ↘ Spec (CommRingCat.of K))
local notation "G" => (pullback a g : Scheme)
local notation "d" => pullback.snd a g
local notation "X" => (pullback c d : Scheme)
local notation "Y" => (pullback c b : Scheme)
local notation "p" => pullback.fst c d
local notation "q" => pullback.snd c d
local notation "j" => productGeometricCurveSection a g b i hi c

local instance parameterOver : (G).Over (Spec (.of K)) := ⟨d⟩
local instance ambientOver : (X).Over (Spec (.of K)) := ⟨p ≫ c⟩
local instance fullSliceOver : (Y).Over (Spec (.of K)) := ⟨pullback.fst c b ≫ c⟩

variable [C.IsProjectiveOver K] [(pullback a g : Scheme).IsProjectiveOver K]
  {H : LineBundleClass (pullback a g)} {n : ℕ} (F : PolarizedCartierFlag H B i n)

local instance ambientProjective : (X).IsProjectiveOver K :=
  isProjectiveOver_product (R := K) («X» := C) («Y» := G)

include F in
set_option backward.isDefEq.respectTransparency false in
/-- A properly cut rational fibre gives positive weighted vertical height on the
whole common flag, whether or not its final curve is connected. -/
theorem weighted_height_of_horizontal_divisor_on_full_product_slice [IsIntegral G] [Nonempty B]
    (hAmple : H.IsAmple)
    (hDim : (((n + 1 : ℕ)) : WithBot ℕ∞) ≤ topologicalKrullDim G)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme,
      Dense ((I.subschemeι ≫ p) '' closure {z}))
    (hSurj : Function.Surjective (I.subschemeι ≫ p))
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (hProper : ((productFiber c b x hx).ker.comap (I.comap j).subschemeι).IsEffectiveCartier) :
    let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (f := c) (s := x) hx).isEffectiveCartier.toInvertibleSheaf)⁻¹
    0 < weightedEulerIntersectionNumber K (LineBundleClass.pullback q H)
      (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹ (LineBundleClass.pullback p V) n := by
  let Is := I.comap j
  let r := pullback.snd c b
  let s := pullback.fst c b
  let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := c) (s := x) hx).isEffectiveCartier.toInvertibleSheaf)⁻¹
  let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
  have hPB : IsPullback j r q i := isPullback_productGeometricCurveSection a g b i hi c
  have hIs := (hI.comap_of_isPullback hPB).isEffectiveCartier
  have : IsFinite (Is.subschemeι ≫ r) :=
    MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap _ hPB) inferInstance
  have hDdim : topologicalKrullDim Is.subscheme ≤ 1 :=
    (Is.subschemeι ≫ r).topologicalKrullDim_le.trans
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension b (n := 1)).le
  have : SmoothOfRelativeDimension 2 (s ≫ c) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp 1 1 s c
  have hYdim : topologicalKrullDim Y ≤ 2 :=
    (relativeDimensionLE_iff_of_field (s ≫ c)).mp inferInstance
  have : (j).IsOver (Spec (.of K)) := ⟨by
    change j ≫ p ≫ c = s ≫ c
    simp [productGeometricCurveSection, s]⟩
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have : Nontrivial C := Scheme.IsCurveOver.nontrivial K C
  have : Flat q := inferInstanceAs (Flat (pullback.snd c d))
  have flag := F.hasPolarizedCartierFlag.baseChange q hPB.flip
  have : IsFinite (I.subschemeι ≫ pullback.snd c (G ↘ Spec (.of K))) :=
    inferInstanceAs (IsFinite (I.subschemeι ≫ q))
  have hPos := positive_vertical_intersection_on_ampleFlag (A := G) (I := I) c b i hi rfl hAmple F hDim
    hI.isEffectiveCartier hHorizontal hSurj x hx hIs rfl hDdim hProper
  change 0 < weightedEulerIntersectionNumber K (LineBundleClass.pullback q H) Z (LineBundleClass.pullback p V) n
  rw [← flag.classIntersectionNumber_eq_weightedEuler hYdim, show Z = _ from rfl,
    LineBundleClass.pullback_inv, hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hIs,
    LineBundleClass.pullback_comp, show j ≫ p = s by simp [productGeometricCurveSection, s],
    ← class_productFiber_eq_pullback c b x hx]
  exact hPos

include F in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine mixed inequality on a disconnected common product slice.
The fibre power identities are imposed on the ambient divisors and remain
valid on every component of the common flag. -/
theorem weighted_agreement_bound_on_full_product_slice
    {L : Type u} [Fintype L] (U : L → B.Opens)
    (hCover : ⨆ t, U t = ⊤) (hDisjoint : Pairwise (Disjoint on U))
    (hConn : ∀ t, GeometricallyConnected ((U t).ι ≫ b))
    {I D : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)]
    (hD : D.IsEffectiveCartier) (hDs : (D.comap j).IsEffectiveCartier)
    (hProper : ((D.comap j).comap (I.comap j).subschemeι).IsEffectiveCartier)
    {ι : Type v} (S : Finset ι) (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (hFibre : ∀ l ∈ S, ((productFiber c b (x l) (hx l)).ker.comap (I.comap j).subschemeι).IsEffectiveCartier)
    {Q : ℕ} (hQ : 0 < Q)
    (hPower : ∀ l ∈ S, let J := (productFiber c d (x l) (hx l)).ker
      D.comap J.subschemeι = (I.comap J.subschemeι) ^ Q)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1) :
    let P := LineBundleClass.pullback q H
    let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
    (S.card : ℤ) * weightedEulerIntersectionNumber K P Z (LineBundleClass.pullback p V) n ≤
      weightedEulerIntersectionNumber K P Z (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ n := by
  let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
  let D₀ := (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹
  let F₀ := F.hasPolarizedCartierFlag
  let T := polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n F₀ U hCover hDisjoint hConn
  apply T.card_mul_weightedIntersection_le_of_components
  intro t
  let Bt := (U t).toScheme
  let bt := (U t).ι ≫ b
  let it := (U t).ι ≫ i
  have hit : it ≫ d = bt := by simp only [it, bt, Category.assoc, hi]
  let jt := productGeometricCurveSection a g bt it hit c
  let rt := pullback.snd c bt
  let pt := pullback.fst c bt
  let v := productClopenComponentMap c b (U t)
  let It := I.comap jt
  let Dt := D.comap jt
  let : B.Over (Spec (.of K)) := ⟨b⟩
  let : Bt.Over (Spec (.of K)) := ⟨bt⟩
  let : (pullback c bt : Scheme).Over (Spec (.of K)) := ⟨pt ≫ c⟩
  have : IsClosedImmersion i := F.isClosedImmersion
  have : i.IsOver (Spec (.of K)) := ⟨hi⟩
  have : B.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K i
  have : IsClosedImmersion (U t).ι :=
    isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hCover hDisjoint t
  have : (U t).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : Bt.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K (U t).ι
  have : SmoothOfRelativeDimension 1 (Bt ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 ((U t).ι ≫ b))
  have : GeometricallyConnected (Bt ↘ Spec (.of K)) := hConn t
  have : Smooth (Bt ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (Bt ↘ Spec (.of K)) := inferInstance
  have : IsIntegral Bt := GeometricallyIntegral.isIntegral_of_subsingleton (Bt ↘ Spec (.of K))
  have hVj : v ≫ j = jt := productClopenComponentMap_comp_geometricCurveSection a g c b i hi (U t)
  have : IsOpenImmersion v := by
    change IsOpenImmersion (productClopenComponentMap c b (U t))
    rw [← productClopenComponentIso_hom_ι c b (U t)]
    infer_instance
  have hPB : IsPullback jt rt q it := isPullback_productGeometricCurveSection a g bt it hit c
  have hIt := (hI.comap_of_isPullback hPB).isEffectiveCartier
  have hDteq : (D.comap j).comap v = Dt := by rw [← comap_comp, hVj]
  have hIteq : (I.comap j).comap v = It := by rw [← comap_comp, hVj]
  have hDt : Dt.IsEffectiveCartier := hDteq ▸ hDs.comap v
  have hP : (Dt.comap It.subschemeι).IsEffectiveCartier := by
    have h := isEffectiveCartier_overlap_comap_of_flat v hProper
    change (((D.comap j).comap v).comap ((I.comap j).comap v).subschemeι).IsEffectiveCartier at h
    rwa [hDteq, hIteq] at h
  have : IsFinite (It.subschemeι ≫ rt) :=
    MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap _ hPB) inferInstance
  have hDdim : topologicalKrullDim It.subscheme ≤ 1 :=
    (It.subschemeι ≫ rt).topologicalKrullDim_le.trans
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension bt (n := 1)).le
  have hFt (l : ι) :
      (productFiber c b (x l) (hx l)).ker.comap v = (productFiber c bt (x l) (hx l)).ker := by
    rw [ker_productFiber_eq_comap c b (x l) (hx l),
      ker_productFiber_eq_comap c bt (x l) (hx l), ← comap_comp]
    congr 1
    simp [v, productClopenComponentMap, bt]
  have hFtProper (l : ι) (hl : l ∈ S) :
      ((productFiber c bt (x l) (hx l)).ker.comap It.subschemeι).IsEffectiveCartier := by
    have h := isEffectiveCartier_overlap_comap_of_flat v (hFibre l hl)
    change (((productFiber c b (x l) (hx l)).ker.comap v).comap
      ((I.comap j).comap v).subschemeι).IsEffectiveCartier at h
    rwa [hFt, hIteq] at h
  have hPowerT (l : ι) (hl : l ∈ S) : let J := (productFiber c bt (x l) (hx l)).ker
      Dt.comap J.subschemeι = (It.comap J.subschemeι) ^ Q := by
    have hF := ker_productFiber_comap_productGeometricCurveSection a g bt it hit c (x l) (hx l)
    have h := comap_fiber_power_eq jt I D (productFiber c d (x l) (hx l)).ker Q (hPower l hl)
    rw [hF] at h
    exact h
  have hMixed := card_mul_intersection_le_product_surface_mixed (B := Bt)
    hIt hDdim hDt hP S x hx hDistinct hFtProper hQ hPowerT V hV
  have hp : jt ≫ p = pt := by simp [jt, pt, productGeometricCurveSection]
  have hZ : LineBundleClass.pullback jt Z = (LineBundleClass.mk hIt.toInvertibleSheaf)⁻¹ := by
    rw [show Z = _ from rfl, LineBundleClass.pullback_inv, hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hIt]
  have hD₀ : LineBundleClass.pullback jt D₀ = (LineBundleClass.mk hDt.toInvertibleSheaf)⁻¹ := by
    rw [show D₀ = _ from rfl, LineBundleClass.pullback_inv, hD.pullback_mk_toInvertibleSheaf hDt]
  change (S.card : ℤ) * T.componentIntersection t Z (LineBundleClass.pullback p V) ≤
    T.componentIntersection t Z D₀
  rw [show T = _ from rfl, componentIntersection_product_curve_flag,
    componentIntersection_product_curve_flag]
  change (S.card : ℤ) * Chow.classIntersectionNumber K (pullback c bt)
    (LineBundleClass.pullback jt Z) (LineBundleClass.pullback jt (LineBundleClass.pullback p V)) ≤
      Chow.classIntersectionNumber K (pullback c bt) (LineBundleClass.pullback jt Z)
        (LineBundleClass.pullback jt D₀)
  rw [hZ, hD₀, LineBundleClass.pullback_comp, hp]
  exact hMixed

#print axioms weighted_height_of_horizontal_divisor_on_full_product_slice
#print axioms weighted_agreement_bound_on_full_product_slice

end
end GonalityDensity
