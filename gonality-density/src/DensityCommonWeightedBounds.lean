import DensityFullCommonProductSlice
import DensityFullProductSliceBounds

/-!
# One polarized flag for the positive height and the mixed lower bound

The avoidance conditions include the chosen vertical fibre, every
agreement fibre, and the mixed overlap. The two numerical bounds
are then supplied by that single actual product flag.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry Proj
open scoped Function

namespace GonalityDensity

universe u v

noncomputable section

open Scheme Scheme.IdealSheafData

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K σ : Type u} [Field k] [Field K] [IsAlgClosed K] [Fintype σ] [DecidableEq σ]
  {A C : Scheme.{u}} (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  [C.Over (Spec (.of K))] [C.IsProjectiveOver K] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))]

local notation "c" => (C ↘ Spec (CommRingCat.of K))
local notation "G" => (pullback a g : Scheme)
local notation "d" => pullback.snd a g
local notation "X" => (pullback c d : Scheme)
local notation "p" => pullback.fst c d
local notation "q" => pullback.snd c d
local notation "O₁" => LineBundleClass.mk (polynomialTwistingLine K σ)

local instance commonBoundsParameterOver : (G).Over (Spec (.of K)) := ⟨d⟩
local instance commonBoundsAmbientOver : (X).Over (Spec (.of K)) := ⟨p ≫ c⟩

variable [(pullback a g : Scheme).IsProjectiveOver K]

local instance commonBoundsAmbientProjective : (X).IsProjectiveOver K :=
  isProjectiveOver_product (R := K) («X» := C) («Y» := G)

set_option backward.isDefEq.respectTransparency false in
/-- A common smooth product flag realizes the positive vertical height and
the weighted lower bound from the distinct actual agreement fibres. -/
theorem exists_common_product_flag_with_weighted_bounds
    {ι : Type v} (S : Finset ι) (m : ℕ) [IsIntegral G]
    (f : G ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion f]
    (hf : f ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K) = d)
    [SmoothOfRelativeDimension (m + 1) d]
    (hAmple : (LineBundleClass.pullback f O₁).IsAmple)
    {I D : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)] [Surjective (I.subschemeι ≫ q)]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme, Dense ((I.subschemeι ≫ p) '' closure {z}))
    (hSurj : Function.Surjective (I.subschemeι ≫ p))
    (hD : D.IsEffectiveCartier) (hProper : (D.comap I.subschemeι).IsEffectiveCartier)
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    {Q : ℕ} (hQ : 0 < Q)
    (hPower : ∀ l ∈ S, let J := (productFiber c d (x l) (hx l)).ker
      D.comap J.subschemeι = (I.comap J.subschemeι) ^ Q) :
    let H := LineBundleClass.pullback f O₁
    let P := LineBundleClass.pullback q H
    let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
    let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (f := c) (s := x₀) hx₀).isEffectiveCartier.toInvertibleSheaf)⁻¹
    ∃ (B : Scheme.{u}) (i : B ⟶ G) (_ : PolarizedCartierFlag H B i m),
      Nonempty B ∧ SmoothOfRelativeDimension 1 (i ≫ d) ∧
      ∃ (L : Type u) (_ : Fintype L) (U : L → B.Opens),
        (⨆ t, U t = ⊤) ∧ Pairwise (Disjoint on U) ∧
        (∀ t, GeometricallyConnected ((U t).ι ≫ i ≫ d)) ∧
        0 < weightedEulerIntersectionNumber K P Z (LineBundleClass.pullback p V) m ∧
        (S.card : ℤ) * weightedEulerIntersectionNumber K P Z (LineBundleClass.pullback p V) m ≤
          weightedEulerIntersectionNumber K P Z (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ m := by
  let J : Option (Option S) → (X).IdealSheafData
    | none => D
    | some none => (productFiber c d x₀ hx₀).ker
    | some (some t) => (productFiber c d (x t.val) (hx t.val)).ker
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have : Nontrivial C := Scheme.IsCurveOver.nontrivial K C
  have : Smooth q := inferInstance
  have : GeometricallyIntegral q := inferInstance
  have : Smooth d := SmoothOfRelativeDimension.smooth (m + 1) d
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian d
  have : IsIntegral (X) := inferInstanceAs (IsIntegral (pullback c d : Scheme))
  have hXreg : IsRegular (X) := IsRegular.of_smooth (q ≫ d)
  have : (X).IsCohenMacaulay := inferInstance
  have : I.subscheme.IsCohenMacaulay := isCohenMacaulay_effectiveCartier_subscheme hI.isEffectiveCartier
  have hJ (t : Option (Option S)) : (J t).IsEffectiveCartier := by
    rcases t with _ | (_ | t)
    · exact hD
    · exact isEffectiveCartier_ker_productFiber c d x₀ hx₀
    · exact isEffectiveCartier_ker_productFiber c d (x t.val) (hx t.val)
  have hJP (t : Option (Option S)) : ((J t).comap I.subschemeι).IsEffectiveCartier := by
    rcases t with _ | (_ | t)
    · exact hProper
    · exact isEffectiveCartier_productFiber_on_horizontal c d hHorizontal x₀ hx₀
    · exact isEffectiveCartier_productFiber_on_horizontal c d hHorizontal (x t.val) (hx t.val)
  obtain ⟨B, i, hB, ⟨F⟩, hSmooth, hIs, hFinite, hOverlap, L, hL, U, hCover, hDisjoint, hConn⟩ :=
    exists_full_common_product_slice a g c m f hf hI J hJ hJP
  let b := i ≫ d
  have : SmoothOfRelativeDimension 1 b := hSmooth
  let j := productGeometricCurveSection a g b i rfl c
  let Is := I.comap j
  have hFibre (y : Spec (.of K) ⟶ C) (hy : y ≫ c = 𝟙 _)
      (h : (((productFiber c d y hy).ker.comap j).comap Is.subschemeι).IsEffectiveCartier) :
      ((productFiber c b y hy).ker.comap Is.subschemeι).IsEffectiveCartier := by
    rwa [ker_productFiber_comap_productGeometricCurveSection a g b i rfl c y hy] at h
  have hProper₀ := hFibre x₀ hx₀ (hOverlap (some none)).2
  have hProperS (l : ι) (hl : l ∈ S) := hFibre (x l) (hx l) (hOverlap (some (some ⟨l, hl⟩))).2
  have hDim : (((m + 1 : ℕ)) : WithBot ℕ∞) ≤ topologicalKrullDim G :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension d).ge
  have hVBox := weighted_height_of_horizontal_divisor_on_full_product_slice a g b i rfl F hAmple hDim
    hI hHorizontal hSurj x₀ hx₀ hProper₀
  let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := c) (s := x₀) hx₀).isEffectiveCartier.toInvertibleSheaf)⁻¹
  have hV : LineBundleClass.eulerDegree K V = 1 := eulerDegree_pointClass_eq_one x₀ hx₀
  have hMixed := weighted_agreement_bound_on_full_product_slice a g b i rfl F U hCover hDisjoint hConn
    hI hD (hOverlap none).1 (hOverlap none).2 S x hx hDistinct hProperS hQ hPower V hV
  exact ⟨B, i, F, hB, hSmooth, L, hL, U, hCover, hDisjoint, hConn, hVBox, hMixed⟩

#print axioms exists_common_product_flag_with_weighted_bounds

end
end GonalityDensity
