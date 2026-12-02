import DensityCommonAbelianWitness
import DensityDescendedFrobeniusProperness
import DensityProductFlagHodge

/-!
# Weighted intersection witness for a descended Cartier divisor

For the actual product over a finite field, Frobenius properness and the
agreement-fibre identity come from descent. The component Hodge sign follows
on the common smooth product flag.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u v

noncomputable section

set_option maxHeartbeats 1300000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K σ : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsGalois k K] [Fintype σ] [DecidableEq σ]
  {C₀ : Scheme.{u}} (c₀ : C₀ ⟶ Spec (.of k)) (A : AbelianVariety k)
  [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyConnected c₀]

local notation "g" => Spec.algebraMap k K
local notation "a" => A.toOver.hom
local notation "C" => (pullback c₀ g : Scheme)
local notation "G" => (pullback a g : Scheme)
local notation "c" => pullback.snd c₀ g
local notation "d" => pullback.snd a g
local notation "X₀" => (pullback c₀ a : Scheme)
local notation "Prod" => (pullback c d : Scheme)
local notation "pC" => pullback.fst c d
local notation "pA" => pullback.snd c d
local notation "δ" => productDescent c₀ a g
local notation "O₁" => LineBundleClass.mk (polynomialTwistingLine K σ)

local instance descendedCurveOver : (C).Over (Spec (.of K)) := ⟨c⟩
local instance descendedParameterOver : (G).Over (Spec (.of K)) := ⟨d⟩
local instance descendedProductOver : (Prod).Over (Spec (.of K)) := ⟨pC ≫ c⟩

set_option backward.isDefEq.respectTransparency false in
/-- A descended horizontal Cartier divisor of bounded rank supplies the
weighted intersection witness from its actual twisted Frobenius pair. -/
theorem exists_densityIntersectionAtFiniteField_of_descended_cartier
    {ι : Type v} (S : Finset ι) (m bound : ℕ)
    [Scheme.IsProjectiveOver K (X := C)]
    (e₀ : G ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion e₀]
    (he₀ : e₀ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K) = d)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    {J : A.toScheme.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hDesc : LineBundleClass.pullback e₀ O₁ =
      LineBundleClass.pullback (pullback.fst a g) (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹)
    (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r] (e : ℕ)
    (he : Nat.card k = r ^ e) (hCard : 0 < Nat.card k)
    {I₀ : (X₀).IdealSheafData} [IrreducibleSpace I₀.subscheme] (hI₀ : I₀.IsEffectiveCartier)
    [IsFinite ((I₀.comap δ).subschemeι ≫ pA)] [Surjective ((I₀.comap δ).subschemeι ≫ pA)]
    (hRank : ((I₀.comap δ).subschemeι ≫ pA).finrank (genericPoint (A.baseChange K).toOver.left) ≤ bound)
    (hHorizontal : ∀ z ∈ genericPoints (I₀.comap δ).subscheme,
      Dense (((I₀.comap δ).subschemeι ≫ pC) '' closure {z}))
    (hSurj : Function.Surjective ((I₀.comap δ).subschemeι ≫ pC))
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    Nonempty (DensityIntersectionAtFiniteField (Nat.card k) S.card bound (RealPicard Prod)) := by
  let I := I₀.comap δ
  let f := twistedProductEndomorphism c d τ (geometricQPowerFrobenius a g e he)
    hτ (geometricQPowerFrobenius_snd a g e he)
  have : SmoothOfRelativeDimension 1 c := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c₀ g))
  have : GeometricallyConnected c := inferInstanceAs (GeometricallyConnected (pullback.snd c₀ g))
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : Smooth d := inferInstanceAs (Smooth (A.baseChange K).toOver.hom)
  have : GeometricallyIntegral d := inferInstanceAs (GeometricallyIntegral (A.baseChange K).toOver.hom)
  have : IsIntegral G := GeometricallyIntegral.isIntegral_of_subsingleton d
  have : SmoothOfRelativeDimension 1 pA := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c d))
  have : Smooth pA := SmoothOfRelativeDimension.smooth 1 pA
  have : GeometricallyIntegral pA := inferInstance
  have : IsIntegral Prod := inferInstanceAs (IsIntegral (pullback c d : Scheme))
  have : IsRegular Prod := IsRegular.of_smooth (pA ≫ d)
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian d
  have : ∀ y : G, IsRegularLocalRing ((G).presheaf.stalk y) := fun y ↦
    isRegularLocalRing_stalk_of_smooth d y
  have hg : Flat g := by
    rw [show g = Spec.map (CommRingCat.ofHom (algebraMap k K)) from rfl,
      Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have : Flat δ := MorphismProperty.of_isPullback (isPullback_productDescent c₀ a g) hg
  have hI : I.IsEffectiveCartier := hI₀.comap δ
  have : I.subscheme.IsCohenMacaulay := isCohenMacaulay_effectiveCartier_subscheme hI
  have hRel : I.IsRelativeEffectiveCartier pA :=
    (isRelativeEffectiveCartier_iff I pA).mpr ⟨hI, flat_finite_cartier_of_smooth_relative_curve pA hI⟩
  have hproper : ((I.comap f).comap I.subschemeι).IsEffectiveCartier :=
    isEffectiveCartier_mixed_on_descended_horizontal c₀ a e he (m + 1) hI₀ τ hτ
      (hSurj (genericPoint C))
  have hpower (l : ι) (hl : l ∈ S) :
      let Jₗ := (productFiber c d (x l) (hx l)).ker
      (I.comap f).comap Jₗ.subschemeι = (I.comap Jₗ.subschemeι) ^ Nat.card k := by
    have h := comap_productAgreementFiber_eq_pow c₀ a g e he hI₀ τ hτ (x l) (hx l) (hAgree l hl)
    simpa only [I, f, ← he, baseChangedFrobenius_eq_geometricQPowerFrobenius,
      productEndomorphism, twistedProductEndomorphism] using h
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd c₀ g))
  have : GeometricallyConnected (C ↘ Spec (.of K)) := inferInstanceAs
    (GeometricallyConnected (pullback.snd c₀ g))
  have : IsFinite (I.subschemeι ≫ pullback.snd (C ↘ Spec (.of K)) d) :=
    inferInstanceAs (IsFinite (I.subschemeι ≫ pA))
  have : Surjective (I.subschemeι ≫ pullback.snd (C ↘ Spec (.of K)) d) :=
    inferInstanceAs (Surjective (I.subschemeι ≫ pA))
  refine exists_densityIntersectionAtFiniteField_of_common_abelian_flag A S m bound e₀ he₀ hJ hDesc r e
    he hCard hRel hRank hHorizontal hSurj x₀ hx₀ x hx hDistinct τ hτ hproper hpower ?_
  intro hProj B i hB
  dsimp only
  intro F L hL U hCover hDisjoint hConn t P
  let H := LineBundleClass.pullback e₀ O₁
  let V := (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := c) (s := x₀) hx₀).isEffectiveCartier.toInvertibleSheaf)⁻¹
  have : (G).IsProjectiveOver K := hProj
  have : SmoothOfRelativeDimension 1 (i ≫ d) := hB
  have : Module.Finite K (σ →₀ K) := Module.Finite.finsupp
  have hO : (O₁).IsAmple := by
    rw [← polynomialProjectiveEmbedding_pullback_twistingLine K σ]
    exact (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (σ →₀ K)
      (by decide : 0 < (1 : ℕ))).pullback (Proj.polynomialProjectiveEmbedding K σ)
  have hH : H.IsAmple := hO.pullback e₀
  have hV : 0 < LineBundleClass.eulerDegree K V := by
    dsimp only [V]
    rw [eulerDegree_pointClass_eq_one x₀ hx₀]
    norm_num
  have hProd : (Prod).IsProjectiveOver K := isProjectiveOver_product (R := K) («X» := C) («Y» := G)
  exact componentPairing_nonpos_of_product_curve_flag a g i U hCover hDisjoint hConn
    hProj hProd H hH m F V hV x₀ hx₀ t P

/-- Specialize the descended-divisor witness to a field of nine elements. -/
theorem exists_densityIntersectionAtThree_of_descended_cartier
    {ι : Type v} (S : Finset ι) (m bound : ℕ)
    [Scheme.IsProjectiveOver K (X := C)]
    (e₀ : G ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion e₀]
    (he₀ : e₀ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ K) = d)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    {J : A.toScheme.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hDesc : LineBundleClass.pullback e₀ O₁ =
      LineBundleClass.pullback (pullback.fst a g) (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹)
    (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r] (e : ℕ)
    (he : Nat.card k = r ^ e) (hNine : Nat.card k = 9)
    {I₀ : (X₀).IdealSheafData} [IrreducibleSpace I₀.subscheme] (hI₀ : I₀.IsEffectiveCartier)
    [IsFinite ((I₀.comap δ).subschemeι ≫ pA)] [Surjective ((I₀.comap δ).subschemeι ≫ pA)]
    (hRank : ((I₀.comap δ).subschemeι ≫ pA).finrank (genericPoint (A.baseChange K).toOver.left) ≤ bound)
    (hHorizontal : ∀ z ∈ genericPoints (I₀.comap δ).subscheme,
      Dense (((I₀.comap δ).subschemeι ≫ pC) '' closure {z}))
    (hSurj : Function.Surjective ((I₀.comap δ).subschemeι ≫ pC))
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    Nonempty (DensityIntersectionAtThree S.card bound (RealPicard Prod)) := by
  obtain ⟨w⟩ := exists_densityIntersectionAtFiniteField_of_descended_cartier c₀ A S m bound
    e₀ he₀ hJ hDesc r e he (by omega) hI₀ hRank hHorizontal hSurj x₀ hx₀ x hx hDistinct τ hτ hAgree
  rw [hNine] at w
  exact ⟨w.atThree⟩

#print axioms exists_densityIntersectionAtThree_of_descended_cartier

end
end GonalityDensity

