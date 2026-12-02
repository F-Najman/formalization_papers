import DensityCommonProductSurfaces
import DensityProductSecondFiber
import DensityRationalFiberDegree
import DensityHorizontalIntersectionRank
import DensityWeightedIntersectionWitness
import DensityDisconnectedFrobenius
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample

/-!
# Normalization of the pairing on a product-curve flag

Every component gives the same horizontal degree of an ambient line
bundle after dividing by the degree of the polarization on that component.
The vertical class of a degree-one line bundle gives the common
normalization, and its numerical pullback is unchanged by an automorphism
of the first curve factor.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function

namespace GonalityDensity

universe u

noncomputable section

open Scheme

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
local notation "p" => pullback.fst c d
local notation "q" => pullback.snd c d
local notation "s" => (p ≫ c)

local instance normalizationParameterOver : (G).Over (Spec (.of K)) := ⟨d⟩
local instance normalizationProductOver : (X).Over (Spec (.of K)) := ⟨s⟩

variable [C.IsProjectiveOver K] [(pullback a g : Scheme).IsProjectiveOver K] [IsIntegral (pullback a g : Scheme)]
  {ι : Type u} [Fintype ι] (H : LineBundleClass (pullback a g)) (n : ℕ)
  (flag : HasPolarizedCartierFlag H i n) (U : ι → B.Opens)
  (hcover : ⨆ t, U t = ⊤) (hdisj : Pairwise (Disjoint on U))
  (hU : ∀ t, GeometricallyConnected ((U t).ι ≫ b))

local instance normalizationAmbientProjective : (X).IsProjectiveOver K :=
  isProjectiveOver_product (R := K) («X» := C) («Y» := G)

local notation "T" => polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n flag U hcover hdisj hU

private theorem flag_isClosedImmersion {D E : Scheme.{u}}
    {P : LineBundleClass E} {e : D ⟶ E} {m : ℕ} (h : HasPolarizedCartierFlag P e m) :
    IsClosedImmersion e := by
  obtain ⟨D', e', j, hj, ⟨F⟩⟩ := h
  rw [← j.inv_hom_id_assoc e, hj]
  have : IsClosedImmersion e' := F.isClosedImmersion
  infer_instance

omit [SmoothOfRelativeDimension 1 b] [IsIntegral (pullback a g : Scheme)] [Fintype ι] in
include hi flag hcover hdisj in
private theorem flagComponent_isProjective (t : ι) :
    letI : (U t).toScheme.Over (Spec (.of K)) := ⟨(U t).ι ≫ b⟩
    (U t).toScheme.IsProjectiveOver K := by
  let : B.Over (Spec (.of K)) := ⟨b⟩
  let : (U t).toScheme.Over (Spec (.of K)) := ⟨(U t).ι ≫ b⟩
  have : i.IsOver (Spec (.of K)) := ⟨hi⟩
  have : (U t).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsClosedImmersion i := flag_isClosedImmersion flag
  have : B.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K i
  have : IsClosedImmersion (U t).ι :=
    isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hcover hdisj t
  exact Scheme.IsProjectiveOver.of_isClosedImmersion K (U t).ι

omit [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
/-- The horizontal intersection on each component is the polarization degree
times the degree on a single common rational parameter fibre. -/
theorem componentIntersection_product_curve_flag_horizontal
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    (y : ∀ t, Spec (.of K) ⟶ (U t).toScheme) (hy : ∀ t, y t ≫ (U t).ι ≫ b = 𝟙 _)
    (t : ι) (L : LineBundleClass X) :
    let Bt := (U t).toScheme
    let it := (U t).ι ≫ i
    letI : Bt.Over (Spec (.of K)) := ⟨(U t).ι ≫ b⟩
    (T).componentIntersection t L (LineBundleClass.pullback q H) =
      LineBundleClass.eulerDegree K (LineBundleClass.pullback it H) *
        LineBundleClass.eulerDegree K
          (LineBundleClass.pullback (productFiber d c z hz ≫ (pullbackSymmetry d c).hom) L) := by
  let bt := (U t).ι ≫ b
  let it := (U t).ι ≫ i
  let Bt := (U t).toScheme
  let Yt := pullback c bt
  let jt := productGeometricCurveSection a g bt it (by rw [Category.assoc, hi]) c
  let : Bt.Over (Spec (.of K)) := ⟨bt⟩
  let : B.Over (Spec (.of K)) := ⟨b⟩
  let : Yt.Over (Spec (.of K)) := ⟨pullback.fst c bt ≫ c⟩
  have : Bt.IsProjectiveOver K := flagComponent_isProjective a g b i hi H n flag U hcover hdisj t
  have : GeometricallyConnected (Bt ↘ Spec (.of K)) := hU t
  have : SmoothOfRelativeDimension 1 (Bt ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 ((U t).ι ≫ b))
  have ht : (y t ≫ it) ≫ d = 𝟙 _ := by simp only [it, Category.assoc, hi, hy]
  have hq : jt ≫ q = pullback.snd c bt ≫ it := by simp [jt, productGeometricCurveSection]
  have hf :
      (productFiber bt c (y t) (hy t) ≫ (pullbackSymmetry bt c).hom) ≫ jt =
        productFiber d c (y t ≫ it) ht ≫ (pullbackSymmetry d c).hom := by
    apply pullback.hom_ext <;> simp [jt, productGeometricCurveSection, productFiber, Category.assoc]
  have hDegree := eulerDegree_productFibers_eq (y t ≫ it) z ht hz
    (LineBundleClass.pullback (pullbackSymmetry d c).hom L)
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp] at hDegree
  change LineBundleClass.eulerDegree K
      (LineBundleClass.pullback (productFiber d c (y t ≫ it) ht ≫ (pullbackSymmetry d c).hom) L) =
    LineBundleClass.eulerDegree K
      (LineBundleClass.pullback (productFiber d c z hz ≫ (pullbackSymmetry d c).hom) L) at hDegree
  change (T).componentIntersection t L (LineBundleClass.pullback q H) = _
  rw [componentIntersection_product_curve_flag, LineBundleClass.pullback_comp, hq,
    ← LineBundleClass.pullback_comp]
  have h := classIntersectionNumber_pullback_second_curve_eq_mul_fiber_degree
    (C := C) (B := Bt) (y t) (hy t) (LineBundleClass.pullback it H) (LineBundleClass.pullback jt L)
  change Chow.classIntersectionNumber K Yt (LineBundleClass.pullback jt L)
      (LineBundleClass.pullback (pullback.snd c bt) (LineBundleClass.pullback it H)) =
    LineBundleClass.eulerDegree K (LineBundleClass.pullback it H) *
      LineBundleClass.eulerDegree K
        (LineBundleClass.pullback (productFiber bt c (y t) (hy t) ≫ (pullbackSymmetry bt c).hom)
          (LineBundleClass.pullback jt L)) at h
  simp only [LineBundleClass.pullback_comp, hf, hDegree] at h ⊢
  exact h

omit [IsIntegral (pullback a g : Scheme)] [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
/-- The vertical component intersection depends on the degree of its curve
class, so curve automorphisms preserve the vertical pairing. -/
theorem componentIntersection_product_curve_flag_vertical
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (t : ι) (V : LineBundleClass C) (L : LineBundleClass X) :
    let Bt := (U t).toScheme
    let bt := (U t).ι ≫ b
    letI : Bt.Over (Spec (.of K)) := ⟨bt⟩
    let jt := productGeometricCurveSection a g bt ((U t).ι ≫ i)
      (by rw [Category.assoc, hi]) c
    (T).componentIntersection t L (LineBundleClass.pullback p V) =
      LineBundleClass.eulerDegree K V *
        LineBundleClass.eulerDegree K (LineBundleClass.pullback (productFiber c bt x hx ≫ jt) L) := by
  let bt := (U t).ι ≫ b
  let Bt := (U t).toScheme
  let jt := productGeometricCurveSection a g bt ((U t).ι ≫ i) (by rw [Category.assoc, hi]) c
  let : Bt.Over (Spec (.of K)) := ⟨bt⟩
  let : B.Over (Spec (.of K)) := ⟨b⟩
  have : Bt.IsProjectiveOver K := flagComponent_isProjective a g b i hi H n flag U hcover hdisj t
  have : GeometricallyConnected (Bt ↘ Spec (.of K)) := hU t
  have : SmoothOfRelativeDimension 1 (Bt ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 ((U t).ι ≫ b))
  have hp : jt ≫ p = pullback.fst c bt := by simp [jt, productGeometricCurveSection]
  change (T).componentIntersection t L (LineBundleClass.pullback p V) = _
  rw [componentIntersection_product_curve_flag, LineBundleClass.pullback_comp, hp]
  have h := classIntersectionNumber_pullback_curve_eq_mul_fiber_degree
    (B := Bt) x hx V (LineBundleClass.pullback jt L)
  rw [LineBundleClass.pullback_comp] at h
  exact h

omit [IsIntegral (pullback a g : Scheme)] in
include hi flag hcover hdisj hU in
set_option backward.isDefEq.respectTransparency false in
/-- A curve automorphism on the first factor preserves the vertical class
numerically on the weighted pairing, with no condition on the second factor. -/
theorem weightedProductFlag_pullback_vertical
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (V : LineBundleClass C) (f : X ⟶ X) (τ : C ⟶ C) [IsIso τ]
    (hτ : τ ≫ c = c) (hf : f ≫ p = p ≫ τ) (L : LineBundleClass X) :
    weightedEulerIntersectionNumber K (LineBundleClass.pullback q H) L
      (LineBundleClass.pullback f (LineBundleClass.pullback p V)) n =
      weightedEulerIntersectionNumber K (LineBundleClass.pullback q H) L
        (LineBundleClass.pullback p V) n := by
  have hw (L D : LineBundleClass X) := (T).sum_componentIntersection_eq_weightedEuler L D
  rw [← hw, ← hw,
    LineBundleClass.pullback_comp, hf, ← LineBundleClass.pullback_comp]
  apply Finset.sum_congr rfl
  intro t _
  have h₁ := componentIntersection_product_curve_flag_vertical a g b i hi H n flag U hcover hdisj hU
    x hx t (LineBundleClass.pullback τ V) L
  have h₂ := componentIntersection_product_curve_flag_vertical a g b i hi H n flag U hcover hdisj hU
    x hx t V L
  simp only [LineBundleClass.eulerDegree_pullback_of_isIso τ hτ] at h₁
  exact h₁.trans h₂.symm

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one vertical class normalizes all component pairings, and the
weighted and componentwise square terms of the factor classes vanish. -/
theorem weightedProductFlag_normalization [Nonempty ι]
    (hAmple : H.IsAmple)
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    (y : ∀ t, Spec (.of K) ⟶ (U t).toScheme) (hy : ∀ t, y t ≫ (U t).ι ≫ b = 𝟙 _)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1) :
    let P := LineBundleClass.pullback q H
    let R := LineBundleClass.pullback p V
    (∀ t, 0 < (T).componentIntersection t R P) ∧
      0 < weightedEulerIntersectionNumber K P R P n ∧
      weightedEulerIntersectionNumber K P R R n = 0 ∧
      (∀ t, (T).componentIntersection t P P = 0) ∧
      (∀ L : LineBundleClass X, ∃ v : ℤ, ∀ t,
        (T).componentIntersection t L P = v * (T).componentIntersection t R P) := by
  let P := LineBundleClass.pullback q H
  let R := LineBundleClass.pullback p V
  let w := productFiber d c z hz ≫ (pullbackSymmetry d c).hom
  let M (t : ι) : ℤ :=
    letI : (U t).toScheme.Over (Spec (.of K)) := ⟨(U t).ι ≫ b⟩
    LineBundleClass.eulerDegree K (LineBundleClass.pullback ((U t).ι ≫ i) H)
  have hHorizontal (t : ι) (L : LineBundleClass X) :
      (T).componentIntersection t L P = M t * LineBundleClass.eulerDegree K (LineBundleClass.pullback w L) :=
    componentIntersection_product_curve_flag_horizontal a g b i hi H n flag U hcover hdisj hU
      z hz y hy t L
  have hwp : w ≫ p = 𝟙 _ := by simp [w, productFiber]
  have hwq : w ≫ q = c ≫ z := by simp [w, productFiber]
  have hNorm (t : ι) : (T).componentIntersection t R P = M t := by
    rw [hHorizontal, show LineBundleClass.pullback w R = V by
      rw [show R = LineBundleClass.pullback p V from rfl, LineBundleClass.pullback_comp, hwp,
        LineBundleClass.pullback_id], hV, mul_one]
  have hM (t : ι) : 0 < M t := by
    let : (U t).toScheme.Over (Spec (.of K)) := ⟨(U t).ι ≫ b⟩
    have : (U t).toScheme.IsProjectiveOver K :=
      flagComponent_isProjective a g b i hi H n flag U hcover hdisj t
    have : IsClosedImmersion i := flag_isClosedImmersion flag
    have : IsClosedImmersion (U t).ι :=
      isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hcover hdisj t
    have hDim : SmoothOfRelativeDimension 1 ((U t).toScheme ↘ Spec (.of K)) :=
      inferInstanceAs (SmoothOfRelativeDimension 1 ((U t).ι ≫ b))
    have : GeometricallyConnected ((U t).toScheme ↘ Spec (.of K)) := hU t
    have hS : Smooth ((U t).toScheme ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
    have hInt : GeometricallyIntegral ((U t).toScheme ↘ Spec (.of K)) := inferInstance
    have : IsIntegral (U t).toScheme := GeometricallyIntegral.isIntegral_of_subsingleton ((U t).toScheme ↘ Spec (.of K))
    have hCurve : (U t).toScheme.IsCurveOver K := Scheme.IsCurveOver.of_smooth K _
    have : Nontrivial (U t).toScheme := Scheme.IsCurveOver.nontrivial K _
    exact (hAmple.pullback ((U t).ι ≫ i)).eulerDegree_pos K
  let : Subsingleton (LineBundleClass (Spec (.of K))) := LineBundleClass.subsingleton_spec (R := K)
  have hSquareH (t : ι) : (T).componentIntersection t P P = 0 := by
    rw [hHorizontal, show LineBundleClass.pullback w P = 1 by
      rw [show P = LineBundleClass.pullback q H from rfl, LineBundleClass.pullback_comp, hwq,
        ← LineBundleClass.pullback_comp, Subsingleton.elim (LineBundleClass.pullback z H) 1,
        LineBundleClass.pullback_one], LineBundleClass.eulerDegree_one, mul_zero]
  have hSquareV (t : ι) : (T).componentIntersection t R R = 0 := by
    let bt := (U t).ι ≫ b
    let : (U t).toScheme.Over (Spec (.of K)) := ⟨bt⟩
    let jt := productGeometricCurveSection a g bt ((U t).ι ≫ i) (by rw [Category.assoc, hi]) c
    have hp : (productFiber c bt x hx ≫ jt) ≫ p = bt ≫ x := by
      simp [jt, productGeometricCurveSection, productFiber, Category.assoc]
    have hpb : LineBundleClass.pullback (productFiber c bt x hx ≫ jt) R = 1 := by
      rw [show R = LineBundleClass.pullback p V from rfl, LineBundleClass.pullback_comp, hp,
        ← LineBundleClass.pullback_comp, Subsingleton.elim (LineBundleClass.pullback x V) 1,
        LineBundleClass.pullback_one]
    have h := componentIntersection_product_curve_flag_vertical a g b i hi H n flag U hcover hdisj hU
      x hx t V R
    change (T).componentIntersection t R R = LineBundleClass.eulerDegree K V *
      LineBundleClass.eulerDegree K (LineBundleClass.pullback (productFiber c bt x hx ≫ jt) R) at h
    rw [hpb, LineBundleClass.eulerDegree_one, mul_zero] at h
    exact h
  refine ⟨fun t ↦ (hNorm t).symm ▸ hM t, ?_, ?_, hSquareH, fun L ↦ ?_⟩
  · change 0 < weightedEulerIntersectionNumber K P R P n
    rw [← (T).sum_componentIntersection_eq_weightedEuler]
    exact Finset.sum_pos (fun t _ ↦ (hNorm t).symm ▸ hM t) Finset.univ_nonempty
  · change weightedEulerIntersectionNumber K P R R n = 0
    rw [← (T).sum_componentIntersection_eq_weightedEuler]
    simp only [hSquareV, Finset.sum_const_zero]
  · refine ⟨LineBundleClass.eulerDegree K (LineBundleClass.pullback w L), fun t ↦ ?_⟩
    rw [hHorizontal, hNorm, mul_comm]

omit [(pullback a g : Scheme).IsProjectiveOver K] [IsIntegral (pullback a g : Scheme)] in
set_option backward.isDefEq.respectTransparency false in
/-- The Euler degree of the actual relative Cartier divisor along a rational
parameter fibre is the rank of the finite divisor at that parameter. -/
theorem eulerDegree_cartier_secondFiber_eq_finrank
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)] :
    let w := productFiber d c z hz ≫ (pullbackSymmetry d c).hom
    LineBundleClass.eulerDegree K
      (LineBundleClass.pullback w (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹) =
      ((I.subschemeι ≫ q).finrank (z (IsLocalRing.closedPoint K)) : ℤ) := by
  let w := productFiber d c z hz ≫ (pullbackSymmetry d c).hom
  have hW : IsPullback w c q z := by
    refine (isPullback_productFiber d c z hz).of_iso (.refl _) (pullbackSymmetry d c)
      (.refl _) (.refl _) ?_ (by simp) (by simp) (by simp)
    simp [w]
  let J := I.comap w
  let j := IdealSheafData.subschemeMap J I w (I.le_map_comap w)
  have hJ : J.IsRelativeEffectiveCartier c := hI.comap_of_isPullback hW
  have hPB : IsPullback j (J.subschemeι ≫ c) (I.subschemeι ≫ q) z :=
    I.isPullback_subschemeMap_comap _ hW
  have : IsFinite (J.subschemeι ≫ c) := MorphismProperty.of_isPullback hPB inferInstance
  have : Flat (I.subschemeι ≫ q) := hI.flat
  have hRank := Scheme.Hom.finrank_of_isPullback _ _ _ _ hPB (IsLocalRing.closedPoint K)
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have hD := hJ.isEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K J
    (IsLocalRing.closedPoint K)
  change LineBundleClass.eulerDegree K
    (LineBundleClass.pullback w (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹) = _
  rw [LineBundleClass.pullback_inv,
    hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hJ.isEffectiveCartier, hD, hRank]

include hi flag hcover hdisj hU in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted horizontal pairing with the relative divisor is its actual
generic rank times the weighted pairing with the degree-one vertical class. -/
theorem weightedProductFlag_horizontal_of_finiteCartier
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    (y : ∀ t, Spec (.of K) ⟶ (U t).toScheme) (hy : ∀ t, y t ≫ (U t).ι ≫ b = 𝟙 _)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)] :
    let P := LineBundleClass.pullback q H
    let R := LineBundleClass.pullback p V
    let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
    weightedEulerIntersectionNumber K P Z P n =
      ((I.subschemeι ≫ q).finrank (genericPoint G) : ℤ) *
        weightedEulerIntersectionNumber K P R P n := by
  let P := LineBundleClass.pullback q H
  let R := LineBundleClass.pullback p V
  let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
  let w := productFiber d c z hz ≫ (pullbackSymmetry d c).hom
  have hwp : w ≫ p = 𝟙 _ := by simp [w, productFiber]
  have hDegreeR : LineBundleClass.eulerDegree K (LineBundleClass.pullback w R) = 1 := by
    rw [show R = LineBundleClass.pullback p V from rfl, LineBundleClass.pullback_comp, hwp,
      LineBundleClass.pullback_id, hV]
  have : LocallyOfFiniteType d := inferInstanceAs (LocallyOfFiniteType (G ↘ Spec (.of K)))
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian d
  have : Flat (I.subschemeι ≫ q) := hI.flat
  have hRank := (I.subschemeι ≫ q).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace
    (z (IsLocalRing.closedPoint K)) (genericPoint G)
  have hDegreeZ := eulerDegree_cartier_secondFiber_eq_finrank a g z hz hI
  change LineBundleClass.eulerDegree K (LineBundleClass.pullback w Z) = _ at hDegreeZ
  rw [hRank] at hDegreeZ
  change weightedEulerIntersectionNumber K P Z P n = _ * weightedEulerIntersectionNumber K P R P n
  have hSum (L D : LineBundleClass X) := (T).sum_componentIntersection_eq_weightedEuler L D
  rw [← hSum, ← hSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hZ := componentIntersection_product_curve_flag_horizontal a g b i hi H n flag U hcover hdisj hU
    z hz y hy t Z
  have hR := componentIntersection_product_curve_flag_horizontal a g b i hi H n flag U hcover hdisj hU
    z hz y hy t R
  let : (U t).toScheme.Over (Spec (.of K)) := ⟨(U t).ι ≫ b⟩
  let M := LineBundleClass.eulerDegree K (LineBundleClass.pullback ((U t).ι ≫ i) H)
  change (T).componentIntersection t Z P =
    M * LineBundleClass.eulerDegree K (LineBundleClass.pullback w Z) at hZ
  change (T).componentIntersection t R P =
    M * LineBundleClass.eulerDegree K (LineBundleClass.pullback w R) at hR
  rw [hDegreeZ] at hZ
  rw [hDegreeR, mul_one] at hR
  rw [hZ, hR, mul_comm]

local notation "P" => LineBundleClass.pullback q H
local notation "W" => fun L D ↦ weightedEulerIntersectionNumber K P L D n

include hi flag hcover hdisj hU in
set_option backward.isDefEq.respectTransparency false in
/-- The actual product flag supplies the square-zero, normalization,
generic-rank, and vertical pullback inputs to the weighted witness. -/
def densityIntersectionAtFiniteField_of_product_flag [Nonempty ι]
    {cardField cardAgreement bound : ℕ} (hAmple : H.IsAmple)
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    (y : ∀ t, Spec (.of K) ⟶ (U t).toScheme) (hy : ∀ t, y t ≫ (U t).ι ≫ b = 𝟙 _)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)]
    (hBound : (I.subschemeι ≫ q).finrank (genericPoint G) ≤ bound)
    (f : X ⟶ X) (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c) (hf : f ≫ p = p ≫ τ)
    (hHeight : 0 < (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback p V))
    (hSelf : ∀ t, 0 ≤ (T).componentIntersection t
      (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹)
    (hIndex : ∀ t L,
      (T).componentPairing t L (realPicardClass (LineBundleClass.pullback p V)) = 0 →
      (T).componentPairing t L (realPicardClass P) = 0 → (T).componentPairing t L L ≤ 0)
    (hH : LineBundleClass.pullback f P = P ^ cardField)
    (hScale : ∀ L D, (W) (LineBundleClass.pullback f L) (LineBundleClass.pullback f D) = (cardField : ℤ) * (W) L D)
    (hMixed : (cardAgreement : ℤ) * (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback p V) ≤ (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback f (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹)) :
    DensityIntersectionAtFiniteField cardField cardAgreement bound (RealPicard X) := by
  let R := LineBundleClass.pullback p V
  let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
  obtain ⟨hM, hTotal, hVV, hHH, hDegree⟩ :=
    weightedProductFlag_normalization a g b i hi H n flag U hcover hdisj hU hAmple
      x hx z hz y hy V hV
  have hZH := weightedProductFlag_horizontal_of_finiteCartier a g b i hi H n flag U hcover hdisj hU
    z hz y hy V hV hI
  have hZZ : 0 ≤ (W) Z Z := by
    change 0 ≤ weightedEulerIntersectionNumber K P Z Z n
    rw [← (T).sum_componentIntersection_eq_weightedEuler]
    exact Finset.sum_nonneg fun t _ ↦ hSelf t
  exact densityIntersectionAtFiniteField_of_weighted_components (T) f R Z hBound hM hTotal hHeight
    hVV hHH hDegree hZH hZZ hIndex
    (weightedProductFlag_pullback_vertical a g b i hi H n flag U hcover hdisj hU x hx V f τ hτ hf)
    hH hScale hMixed

/-- The product-flag witness specialized to a field of nine elements. -/
def densityIntersectionAtThree_of_product_flag [Nonempty ι]
    {cardAgreement bound : ℕ} (hAmple : H.IsAmple)
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    (y : ∀ t, Spec (.of K) ⟶ (U t).toScheme) (hy : ∀ t, y t ≫ (U t).ι ≫ b = 𝟙 _)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)]
    (hBound : (I.subschemeι ≫ q).finrank (genericPoint G) ≤ bound)
    (f : X ⟶ X) (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c) (hf : f ≫ p = p ≫ τ)
    (hHeight : 0 < (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback p V))
    (hSelf : ∀ t, 0 ≤ (T).componentIntersection t
      (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹)
    (hIndex : ∀ t L,
      (T).componentPairing t L (realPicardClass (LineBundleClass.pullback p V)) = 0 →
      (T).componentPairing t L (realPicardClass P) = 0 → (T).componentPairing t L L ≤ 0)
    (hH : LineBundleClass.pullback f P = P ^ (9 : ℕ))
    (hScale : ∀ L D, (W) (LineBundleClass.pullback f L) (LineBundleClass.pullback f D) = 9 * (W) L D)
    (hMixed : (cardAgreement : ℤ) * (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback p V) ≤ (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback f (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹)) :
    DensityIntersectionAtThree cardAgreement bound (RealPicard X) := by
  exact (densityIntersectionAtFiniteField_of_product_flag a g b i hi H n flag U hcover hdisj hU
    (cardField := 9) hAmple x hx z hz y hy V hV hI hBound f τ hτ hf hHeight hSelf hIndex hH
    (by simpa only [Nat.cast_ofNat] using hScale) hMixed).atThree

omit [IsIntegral (pullback a g : Scheme)] [GeometricallyConnected (C ↘ Spec (.of K))] in
include hi in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine twisted Frobenius supplies both scaling hypotheses for a
descended Cartier polarization on an actual product flag. -/
theorem weightedProductFlag_twistedFrobenius_scaling
    [IsAlgClosed K] (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r]
    (e : ℕ) (he : Nat.card k = r ^ e)
    {J : A.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (F : HasPolarizedCartierFlag
      (LineBundleClass.pullback (pullback.fst a g) (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹) i n)
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c) :
    let H₀ := (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹
    let P₀ := LineBundleClass.pullback (q ≫ pullback.fst a g) H₀
    let f := twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
      hτ (geometricQPowerFrobenius_snd a g e he)
    LineBundleClass.pullback f P₀ = P₀ ^ Nat.card k ∧
      ∀ L D, weightedEulerIntersectionNumber K P₀ (LineBundleClass.pullback f L)
        (LineBundleClass.pullback f D) n =
        (Nat.card k : ℤ) * weightedEulerIntersectionNumber K P₀ L D n := by
  let : B.Over (Spec (.of K)) := ⟨b⟩
  have : i.IsOver (Spec (.of K)) := ⟨hi⟩
  have : IsClosedImmersion i := flag_isClosedImmersion F
  have hB : B.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K i
  exact ⟨lineBundleClass_pullback_twisted_qPowerFrobenius_cartier a g r e he c hJ τ hτ,
    weightedEulerIntersectionNumber_twisted_qPowerFrobenius_on_smooth_slice a g b i hi r e he c
      inferInstance hB _ n F τ hτ inferInstance⟩

include hi hcover hdisj hU in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the weighted witness with the actual twisted Frobenius and
the finite generic rank of the horizontal divisor. The remaining numerical
hypotheses are the vertical height, self-intersection, Hodge and mixed bounds. -/
def densityIntersectionAtFiniteField_of_twisted_product_flag [Nonempty ι]
    [IsAlgClosed K] (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r]
    (e : ℕ) (he : Nat.card k = r ^ e)
    {J : A.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (F : HasPolarizedCartierFlag H i n)
    (hDesc : H = LineBundleClass.pullback (pullback.fst a g) (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹)
    {cardAgreement bound : ℕ} (hAmple : H.IsAmple)
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    (y : ∀ t, Spec (.of K) ⟶ (U t).toScheme) (hy : ∀ t, y t ≫ (U t).ι ≫ b = 𝟙 _)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)]
    (hBound : (I.subschemeι ≫ q).finrank (genericPoint G) ≤ bound)
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hHeight : 0 < (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback p V))
    (hSelf : let T₁ := polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n F U hcover hdisj hU
      ∀ t, 0 ≤ T₁.componentIntersection t
        (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹)
    (hIndex : let T₁ := polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n F U hcover hdisj hU
      ∀ t L, T₁.componentPairing t L (realPicardClass (LineBundleClass.pullback p V)) = 0 →
        T₁.componentPairing t L (realPicardClass P) = 0 → T₁.componentPairing t L L ≤ 0)
    (hMixed :
      let f :=
        twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
          hτ (geometricQPowerFrobenius_snd a g e he)
      let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (cardAgreement : ℤ) * (W) Z (LineBundleClass.pullback p V) ≤
        (W) Z (LineBundleClass.pullback f Z)) :
    DensityIntersectionAtFiniteField (Nat.card k) cardAgreement bound (RealPicard X) := by
  let f := twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
    hτ (geometricQPowerFrobenius_snd a g e he)
  have hf : f ≫ p = p ≫ τ := by simp [f, twistedProductEndomorphism]
  have hs := weightedProductFlag_twistedFrobenius_scaling a g b i hi n r e he hJ (hDesc ▸ F) τ hτ
  dsimp only at hs
  rcases hs with ⟨hP, hScale⟩
  have hP' : LineBundleClass.pullback f P = P ^ Nat.card k := by
    simpa only [hDesc, LineBundleClass.pullback_comp] using hP
  have hScale' (L D : LineBundleClass X) :
      (W) (LineBundleClass.pullback f L) (LineBundleClass.pullback f D) = (Nat.card k : ℤ) * (W) L D := by
    simpa only [hDesc, LineBundleClass.pullback_comp] using hScale L D
  exact densityIntersectionAtFiniteField_of_product_flag a g b i hi H n F U hcover hdisj hU
    hAmple x hx z hz y hy V hV hI hBound f τ hτ hf hHeight hSelf hIndex hP' hScale' hMixed

/-- The twisted product-flag witness specialized to a field of nine elements. -/
def densityIntersectionAtThree_of_twisted_product_flag [Nonempty ι]
    [IsAlgClosed K] (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r]
    (e : ℕ) (he : Nat.card k = r ^ e) (hNine : Nat.card k = 9)
    {J : A.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (F : HasPolarizedCartierFlag H i n)
    (hDesc : H = LineBundleClass.pullback (pullback.fst a g) (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹)
    {cardAgreement bound : ℕ} (hAmple : H.IsAmple)
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    (z : Spec (.of K) ⟶ G) (hz : z ≫ d = 𝟙 _)
    (y : ∀ t, Spec (.of K) ⟶ (U t).toScheme) (hy : ∀ t, y t ≫ (U t).ι ≫ b = 𝟙 _)
    (V : LineBundleClass C) (hV : LineBundleClass.eulerDegree K V = 1)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)]
    (hBound : (I.subschemeι ≫ q).finrank (genericPoint G) ≤ bound)
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hHeight : 0 < (W) (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback p V))
    (hSelf : let T₁ := polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n F U hcover hdisj hU
      ∀ t, 0 ≤ T₁.componentIntersection t
        (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹)
    (hIndex : let T₁ := polarizedSurfaceComponents_of_product_curve_flag a g c b i hi H n F U hcover hdisj hU
      ∀ t L, T₁.componentPairing t L (realPicardClass (LineBundleClass.pullback p V)) = 0 →
        T₁.componentPairing t L (realPicardClass P) = 0 → T₁.componentPairing t L L ≤ 0)
    (hMixed :
      let f :=
        twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
          hτ (geometricQPowerFrobenius_snd a g e he)
      let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
      (cardAgreement : ℤ) * (W) Z (LineBundleClass.pullback p V) ≤
        (W) Z (LineBundleClass.pullback f Z)) :
    DensityIntersectionAtThree cardAgreement bound (RealPicard X) := by
  have w := densityIntersectionAtFiniteField_of_twisted_product_flag a g b i hi H n U hcover hdisj hU
    r e he hJ F hDesc hAmple x hx z hz y hy V hV hI hBound τ hτ hHeight hSelf hIndex hMixed
  rw [hNine] at w
  exact w.atThree

#print axioms densityIntersectionAtThree_of_twisted_product_flag

#print axioms weightedProductFlag_twistedFrobenius_scaling

#print axioms densityIntersectionAtThree_of_product_flag

#print axioms eulerDegree_cartier_secondFiber_eq_finrank
#print axioms weightedProductFlag_horizontal_of_finiteCartier

#print axioms weightedProductFlag_pullback_vertical
#print axioms weightedProductFlag_normalization

#print axioms componentIntersection_product_curve_flag_horizontal
#print axioms componentIntersection_product_curve_flag_vertical

end
end GonalityDensity
