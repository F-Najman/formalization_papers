import DensityCommonWeightedBounds
import DensityCommonAbelianSelfIntersection
import DensityWeightedProductNormalization
import DensityPolynomialSurfaceHodge
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# The weighted witness from a single abelian product flag

The same flag supplies the vertical height, the mixed lower bound, and the
component self-intersection inequalities. The remaining inputs are geometric
properness of the ambient mixed overlap and the component Hodge inequalities,
together with descent of the polarization and the agreement identities.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Proj
open scoped Function

namespace GonalityDensity

universe u v

noncomputable section

open Scheme Scheme.IdealSheafData

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exists_rational_section_of_nonempty
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} [Nonempty Y]
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    ∃ y : Spec (.of K) ⟶ Y, y ≫ f = 𝟙 _ := by
  obtain ⟨y, hy, _⟩ := IsLocallyClosed.exists_rationalPoint_mem
    (isOpen_univ.isLocallyClosed) f (Set.univ_nonempty : (Set.univ : Set Y).Nonempty)
  exact ⟨y, hy⟩

variable {k K σ : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  [Fintype σ] [DecidableEq σ] (A : AbelianVariety k) {C : Scheme.{u}}
  [C.Over (Spec (.of K))] [C.IsProjectiveOver K]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]

local notation "c" => (C ↘ Spec (CommRingCat.of K))
local notation "g" => Spec.algebraMap k K
local notation "a" => A.toOver.hom
local notation "G" => (pullback a g : Scheme)
local notation "d" => pullback.snd a g
local notation "X" => (pullback c d : Scheme)
local notation "p" => pullback.fst c d
local notation "q" => pullback.snd c d
local notation "O₁" => LineBundleClass.mk (polynomialTwistingLine K σ)

local instance witnessParameterOver : (G).Over (Spec (.of K)) := ⟨d⟩
local instance witnessAmbientOver : (X).Over (Spec (.of K)) := ⟨p ≫ c⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual polarized product flag gives a weighted density witness for
the relative Cartier divisor, once the geometric properness and component
Hodge hypotheses are available. -/
theorem exists_densityIntersectionAtFiniteField_of_common_abelian_flag
    {ι : Type v} (S : Finset ι) (m bound : ℕ)
    (e₀ : G ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion e₀]
    (he₀ : e₀ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K) = d)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    {J : A.toOver.left.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hDesc : LineBundleClass.pullback e₀ O₁ =
      LineBundleClass.pullback (pullback.fst a g) (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹)
    (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r] (e : ℕ)
    (he : Nat.card k = r ^ e) (hCard : 0 < Nat.card k)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)] [Surjective (I.subschemeι ≫ q)]
    (hRank : (I.subschemeι ≫ q).finrank (genericPoint (A.baseChange K).toOver.left) ≤ bound)
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme, Dense ((I.subschemeι ≫ p) '' closure {z}))
    (hSurj : Function.Surjective (I.subschemeι ≫ p))
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hProper :
      let f :=
        twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
          hτ (geometricQPowerFrobenius_snd a g e he)
      ((I.comap f).comap I.subschemeι).IsEffectiveCartier)
    (hPower :
      let f :=
        twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
          hτ (geometricQPowerFrobenius_snd a g e he)
      ∀ l ∈ S, let Jₗ := (productFiber c d (x l) (hx l)).ker
        (I.comap f).comap Jₗ.subschemeι = (I.comap Jₗ.subschemeι) ^ Nat.card k)
    (hIndex :
      ∀ (hProj : (G).IsProjectiveOver K) (B : Scheme.{u}) (i : B ⟶ G)
        (hB : SmoothOfRelativeDimension 1 (i ≫ d)),
      letI := hProj
      letI := hB
      letI : (X).IsProjectiveOver K := isProjectiveOver_product (R := K) («X» := C) («Y» := G)
      let H := LineBundleClass.pullback e₀ O₁
      let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        (f := c) (s := x₀) hx₀).isEffectiveCartier.toInvertibleSheaf)⁻¹
      ∀ (F : PolarizedCartierFlag H B i m) (L : Type u) (_ : Fintype L)
        (U : L → B.Opens) (hCover : ⨆ t, U t = ⊤) (hDisjoint : Pairwise (Disjoint on U))
        (hConn : ∀ t, GeometricallyConnected ((U t).ι ≫ i ≫ d)),
        let T := polarizedSurfaceComponents_of_product_curve_flag a g c (i ≫ d) i rfl H m
          F.hasPolarizedCartierFlag U hCover hDisjoint hConn
        ∀ t P, T.componentPairing t P (realPicardClass (LineBundleClass.pullback p V)) = 0 →
          T.componentPairing t P (realPicardClass (LineBundleClass.pullback q H)) = 0 →
          T.componentPairing t P P ≤ 0) :
    Nonempty (DensityIntersectionAtFiniteField (Nat.card k) S.card bound (RealPicard X)) := by
  let H := LineBundleClass.pullback e₀ O₁
  let f := twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
    hτ (geometricQPowerFrobenius_snd a g e he)
  have hF := geometricQPowerFrobenius_finite_flat_rank a g r (m + 1) e he
  have : Flat f := MorphismProperty.of_isPullback
    (isPullback_twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
      hτ (geometricQPowerFrobenius_snd a g e he)).flip hF.2.1
  have : SmoothOfRelativeDimension (m + 1) d :=
    inferInstanceAs (SmoothOfRelativeDimension (m + 1) (pullback.snd A.toOver.hom g))
  have : Module.Finite K (σ →₀ K) := Module.Finite.finsupp
  have hO : (O₁).IsAmple := by
    rw [← polynomialProjectiveEmbedding_pullback_twistingLine K σ]
    exact (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (σ →₀ K) (by decide : 0 < (1 : ℕ))).pullback
      (Proj.polynomialProjectiveEmbedding K σ)
  have hAmple := hO.pullback e₀
  let D := I.comap f
  have hD : D.IsEffectiveCartier := hI.isEffectiveCartier.comap f
  have : e₀.IsOver (Spec (.of K)) := ⟨he₀⟩
  have hProj : (G).IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K e₀
  have : (X).IsProjectiveOver K := isProjectiveOver_product (R := K) («X» := C) («Y» := G)
  have : GeometricallyIntegral d := inferInstanceAs (GeometricallyIntegral (A.baseChange K).toOver.hom)
  have : IsIntegral G := GeometricallyIntegral.isIntegral_of_subsingleton d
  obtain ⟨B, i, F, hB, hSmooth, L, hL, U, hCover, hDisjoint, hConn, hHeight, hMixed⟩ :=
    exists_common_product_flag_with_weighted_bounds a g S m e₀ he₀ hAmple hI
      hHorizontal hSurj hD hProper x₀ hx₀ x hx hDistinct hCard hPower
  let b := i ≫ d
  have : SmoothOfRelativeDimension 1 b := hSmooth
  have : Nonempty L := by
    have h := hCover.symm ▸ Opens.mem_top (Classical.choice hB)
    obtain ⟨t, _⟩ := Opens.mem_iSup.mp h
    exact ⟨t⟩
  obtain ⟨z, hz⟩ := exists_rational_section_of_nonempty d
  have hy (t : L) : ∃ y : Spec (.of K) ⟶ (U t).toScheme, y ≫ (U t).ι ≫ b = 𝟙 _ := by
    have : GeometricallyConnected ((U t).ι ≫ b) := hConn t
    have : Nonempty (U t).toScheme :=
      (GeometricallyConnected.connectedSpace_of_subsingleton ((U t).ι ≫ b)).toNonempty
    have : SmoothOfRelativeDimension 1 ((U t).ι ≫ b) := inferInstance
    have : Smooth ((U t).ι ≫ b) := SmoothOfRelativeDimension.smooth 1 _
    exact exists_rational_section_of_nonempty ((U t).ι ≫ b)
  choose y hy using hy
  let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := c) (s := x₀) hx₀).isEffectiveCartier.toInvertibleSheaf)⁻¹
  let Z := (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf)⁻¹
  have hV : LineBundleClass.eulerDegree K V = 1 := eulerDegree_pointClass_eq_one x₀ hx₀
  have hDclass : (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ = LineBundleClass.pullback f Z := by
    rw [show Z = _ from rfl, LineBundleClass.pullback_inv, hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hD]
  rw [hDclass] at hMixed
  exact ⟨densityIntersectionAtFiniteField_of_twisted_product_flag a g b i rfl H m U hCover hDisjoint hConn
    r e he hJ F.hasPolarizedCartierFlag hDesc hAmple x₀ hx₀ z hz y hy V hV hI hRank τ hτ
    hHeight (componentIntersection_self_nonneg_of_abelian_horizontal A b i rfl F U hCover hDisjoint
      hConn hI hHorizontal) (hIndex hProj B i hSmooth F L hL U hCover hDisjoint hConn) hMixed⟩

/-- Specialize the weighted flag witness to a field of nine elements. -/
theorem exists_densityIntersectionAtThree_of_common_abelian_flag
    {ι : Type v} (S : Finset ι) (m bound : ℕ)
    (e₀ : G ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion e₀]
    (he₀ : e₀ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K) = d)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    {J : A.toOver.left.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hDesc : LineBundleClass.pullback e₀ O₁ =
      LineBundleClass.pullback (pullback.fst a g) (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹)
    (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r] (e : ℕ)
    (he : Nat.card k = r ^ e) (hNine : Nat.card k = 9)
    {I : (X).IdealSheafData} (hI : I.IsRelativeEffectiveCartier q)
    [IsFinite (I.subschemeι ≫ q)] [Surjective (I.subschemeι ≫ q)]
    (hRank : (I.subschemeι ≫ q).finrank (genericPoint (A.baseChange K).toOver.left) ≤ bound)
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme, Dense ((I.subschemeι ≫ p) '' closure {z}))
    (hSurj : Function.Surjective (I.subschemeι ≫ p))
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hProper :
      let f :=
        twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
          hτ (geometricQPowerFrobenius_snd a g e he)
      ((I.comap f).comap I.subschemeι).IsEffectiveCartier)
    (hPower :
      let f :=
        twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
          hτ (geometricQPowerFrobenius_snd a g e he)
      ∀ l ∈ S, let Jₗ := (productFiber c d (x l) (hx l)).ker
        (I.comap f).comap Jₗ.subschemeι = (I.comap Jₗ.subschemeι) ^ 9)
    (hIndex :
      ∀ (hProj : (G).IsProjectiveOver K) (B : Scheme.{u}) (i : B ⟶ G)
        (hB : SmoothOfRelativeDimension 1 (i ≫ d)),
      letI := hProj
      letI := hB
      letI : (X).IsProjectiveOver K := isProjectiveOver_product (R := K) («X» := C) («Y» := G)
      let H := LineBundleClass.pullback e₀ O₁
      let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        (f := c) (s := x₀) hx₀).isEffectiveCartier.toInvertibleSheaf)⁻¹
      ∀ (F : PolarizedCartierFlag H B i m) (L : Type u) (_ : Fintype L)
        (U : L → B.Opens) (hCover : ⨆ t, U t = ⊤) (hDisjoint : Pairwise (Disjoint on U))
        (hConn : ∀ t, GeometricallyConnected ((U t).ι ≫ i ≫ d)),
        let T := polarizedSurfaceComponents_of_product_curve_flag a g c (i ≫ d) i rfl H m
          F.hasPolarizedCartierFlag U hCover hDisjoint hConn
        ∀ t P, T.componentPairing t P (realPicardClass (LineBundleClass.pullback p V)) = 0 →
          T.componentPairing t P (realPicardClass (LineBundleClass.pullback q H)) = 0 →
          T.componentPairing t P P ≤ 0) :
    Nonempty (DensityIntersectionAtThree S.card bound (RealPicard X)) := by
  obtain ⟨w⟩ := exists_densityIntersectionAtFiniteField_of_common_abelian_flag A S m bound
    e₀ he₀ hJ hDesc r e he (by omega) hI hRank hHorizontal hSurj x₀ hx₀ x hx hDistinct
    τ hτ hProper (by simpa only [hNine] using hPower) hIndex
  rw [hNine] at w
  exact ⟨w.atThree⟩

#print axioms exists_densityIntersectionAtThree_of_common_abelian_flag

end
end GonalityDensity
