import DensityProductSurfaceHodge
import DensityCommonProductSurfaces
import DensityWeightedProductNormalization
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! # Hodge nonpositivity on the components of a common product flag -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct Function
open Scheme

namespace GonalityDensity

universe u

noncomputable section

set_option maxHeartbeats 1000000

private theorem realBilinForm_ext_lineBundleClass {X : Scheme.{u}}
    (F G : LinearMap.BilinForm ℝ (RealPicard X))
    (h : ∀ L M, F (realPicardClass L) (realPicardClass M) =
      G (realPicardClass L) (realPicardClass M)) :
    ∀ P Q, F P Q = G P Q := by
  intro P Q
  induction P using TensorProduct.inductionOn with
  | add P P' hP hP' =>
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left, hP, hP']
  | tmul r P =>
    induction Q using TensorProduct.inductionOn with
    | add Q Q' hQ hQ' =>
      rw [LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right, hQ, hQ']
    | tmul s Q =>
      have hP : r ⊗ₜ[ℤ] P = r • realPicardClass P.toMul :=
        TensorProduct.tmul_eq_smul_one_tmul _ _
      have hQ : s ⊗ₜ[ℤ] Q = s • realPicardClass Q.toMul :=
        TensorProduct.tmul_eq_smul_one_tmul _ _
      rw [hP, hQ, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, h]

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K]
  {A B C : Scheme.{u}} (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  [C.Over (Spec (.of K))] [C.IsProjectiveOver K]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))]
  (i : B ⟶ pullback a g)
  [SmoothOfRelativeDimension 1 (i ≫ pullback.snd a g)]
  {ι : Type u} (U : ι → B.Opens) (hCover : ⨆ t, U t = ⊤)
  (hDisjoint : Pairwise (Disjoint on U))
  (hConn : ∀ t, GeometricallyConnected ((U t).ι ≫ i ≫ pullback.snd a g))

local notation "c" => (C ↘ Spec (CommRingCat.of K))
local notation "G" => (pullback a g : Scheme)
local notation "d" => pullback.snd a g
local notation "Prod" => (pullback c d : Scheme)
local notation "p" => pullback.fst c d
local notation "q" => pullback.snd c d

local instance flagHodgeParameterOver : (G).Over (Spec (.of K)) := ⟨d⟩
local instance flagHodgeAmbientOver : (Prod).Over (Spec (.of K)) := ⟨p ≫ c⟩
set_option backward.isDefEq.respectTransparency false in
/-- The Hodge sign required by the weighted proof holds on each component of
the actual smooth common product section. -/
theorem componentPairing_nonpos_of_product_curve_flag
    (hG : Scheme.IsProjectiveOver K (X := G))
    (hProj : Scheme.IsProjectiveOver K (X := Prod))
    (H : LineBundleClass G) (hH : H.IsAmple) (m : ℕ)
    (F : PolarizedCartierFlag H B i m) (V : LineBundleClass C)
    (hV : 0 < LineBundleClass.eulerDegree K V)
    (x : Spec (.of K) ⟶ C) (hx : x ≫ (C ↘ Spec (.of K)) = 𝟙 _) (t : ι)
    (P : RealPicard Prod) :
    let T := polarizedSurfaceComponents_of_product_curve_flag a g c (i ≫ d) i rfl H m
      F.hasPolarizedCartierFlag U hCover hDisjoint hConn
    letI := hProj
    let pairing := T.componentPairing t
    pairing P (realPicardClass (LineBundleClass.pullback p V)) = 0 →
    pairing P (realPicardClass (LineBundleClass.pullback q H)) = 0 →
      pairing P P ≤ 0 := by
  have := hProj
  have := hG
  dsimp only
  intro hPV hPH
  let Bt := (U t).toScheme
  let b := i ≫ d
  let : Bt.Over (Spec (.of K)) := ⟨(U t).ι ≫ b⟩
  let bt := Bt ↘ Spec (.of K)
  let it := (U t).ι ≫ i
  let Yt := pullback c bt
  let jt := productGeometricCurveSection a g bt it (Category.assoc _ _ _) c
  let T := polarizedSurfaceComponents_of_product_curve_flag a g c b i rfl H m
    F.hasPolarizedCartierFlag U hCover hDisjoint hConn
  let : B.Over (Spec (.of K)) := ⟨b⟩
  let : Yt.Over (Spec (.of K)) := ⟨pullback.fst c bt ≫ c⟩
  have : i.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : (U t).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsClosedImmersion i := F.isClosedImmersion
  have : IsClosedImmersion (U t).ι :=
    isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hCover hDisjoint t
  have hBP : B.IsProjectiveOver K :=
    @Scheme.IsProjectiveOver.of_isClosedImmersion K _ B ‹B.Over (Spec (.of K))›
      G (flagHodgeParameterOver a g) hG i inferInstance inferInstance
  have : Bt.IsProjectiveOver K :=
    @Scheme.IsProjectiveOver.of_isClosedImmersion K _ Bt ‹Bt.Over (Spec (.of K))›
      B ‹B.Over (Spec (.of K))› hBP (U t).ι inferInstance inferInstance
  have : SmoothOfRelativeDimension 1 (Bt ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 1 ((U t).ι ≫ (i ≫ d))
    infer_instance
  have : GeometricallyConnected (Bt ↘ Spec (.of K)) := hConn t
  have : Smooth (Bt ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (Bt ↘ Spec (.of K)) := inferInstance
  have : IsIntegral Bt := GeometricallyIntegral.isIntegral_of_subsingleton (Bt ↘ Spec (.of K))
  have hdimB : topologicalKrullDim Bt = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (Bt ↘ Spec (.of K))
  have : Bt.IsCurveOver K := ⟨hdimB⟩
  have : Nontrivial Bt := Scheme.IsCurveOver.nontrivial K Bt
  have : IsClosedImmersion it := inferInstanceAs (IsClosedImmersion ((U t).ι ≫ i))
  let Ht := LineBundleClass.pullback it H
  have hHt : 0 < LineBundleClass.eulerDegree K Ht := (hH.pullback it).eulerDegree_pos K
  have : Yt.IsProjectiveOver K := isProjectiveOver_product (R := K) (X := C) (Y := Bt)
  obtain ⟨hYs, _, _, hYint, hYdim⟩ := product_geometric_curves_geometry c bt
  have : IsIntegral (pullback c bt) := hYint
  have : SmoothOfRelativeDimension 2 (Yt ↘ Spec (.of K)) := hYs
  have : Smooth (Yt ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular (pullback c bt : Scheme) := IsRegular.of_smooth (Yt ↘ Spec (.of K))
  have : ∀ z : (pullback c bt : Scheme),
    UniqueFactorizationMonoid ((pullback c bt : Scheme).presheaf.stalk z) := fun z ↦
    IsRegular.uniqueFactorizationMonoid_stalk z
      (WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim z).trans hYdim.le))
  obtain ⟨y, hy, _⟩ := IsLocallyClosed.exists_rationalPoint_mem
    (isOpen_univ.isLocallyClosed) (Bt ↘ Spec (.of K)) (Set.univ_nonempty : (Set.univ : Set Bt).Nonempty)
  have hpair : ∀ Q R, T.componentPairing t Q R = realSlicedIntersectionForm K jt hYdim.le Q R := by
    apply realBilinForm_ext_lineBundleClass
    intro L M
    rw [T.componentPairing_class, realSlicedIntersectionForm_class, slicedIntersectionForm_apply]
    exact_mod_cast componentIntersection_product_curve_flag a g c b i rfl H m
      F.hasPolarizedCartierFlag U hCover hDisjoint hConn t L M
  have hp : jt ≫ p = pullback.fst c bt := by simp [jt, productGeometricCurveSection]
  have hq : jt ≫ q = pullback.snd c bt ≫ it := by simp [jt, productGeometricCurveSection]
  let R := jt.picardPullbackLinearMap.baseChange ℝ P
  have hFirst :
      realSurfaceIntersectionForm (k := K) hYdim.le R
        (realPicardClass (LineBundleClass.pullback (pullback.fst c bt) V)) = 0 := by
    rw [hpair, realSlicedIntersectionForm, LinearMap.compl₁₂_apply] at hPV
    simpa only [R, realPicardClass, LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul, LineBundleClass.pullback_comp, hp] using hPV
  have hSecond :
      realSurfaceIntersectionForm (k := K) hYdim.le R
        (realPicardClass (LineBundleClass.pullback (pullback.snd c bt) Ht)) = 0 := by
    rw [hpair, realSlicedIntersectionForm, LinearMap.compl₁₂_apply] at hPH
    simpa only [R, Ht, realPicardClass, LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul, LineBundleClass.pullback_comp, hq] using hPH
  rw [hpair, realSlicedIntersectionForm, LinearMap.compl₁₂_apply]
  exact realSurface_hodge_nonpos_of_product_fibre_classes (C := C) (B := Bt) x hx y hy hYdim.le V Ht hV hHt R
    hFirst hSecond

#print axioms componentPairing_nonpos_of_product_curve_flag

end
end GonalityDensity

