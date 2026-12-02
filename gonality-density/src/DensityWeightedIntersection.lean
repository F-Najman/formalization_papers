import Lemma43Intersection
import SurfaceFrobeniusProjection

/-!
# Weighted intersection from a curve section

An actual curve section in the second factor gives a symmetric intersection pairing
on the Picard group of the full product, with no restriction on its dimension.
A curve section defined over the finite field commutes with coefficient Frobenius.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

/-- The successive closed immersions in a complete intersection of one polarization.
At each step the line bundle of the effective Cartier divisor is the restriction
of the same ambient line-bundle class. -/
inductive PolarizedCartierFlag {A : Scheme.{u}} (H : LineBundleClass A) :
    (B : Scheme.{u}) → (B ⟶ A) → ℕ → Type (u + 1)
  | base : PolarizedCartierFlag H A (𝟙 A) 0
  | cut {B : Scheme.{u}} {i : B ⟶ A} {n : ℕ}
      (previous : PolarizedCartierFlag H B i n) (I : B.IdealSheafData)
      (hI : I.IsEffectiveCartier)
      (hclass : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = LineBundleClass.pullback i H) :
      PolarizedCartierFlag H I.subscheme (I.subschemeι ≫ i) (n + 1)

theorem PolarizedCartierFlag.isClosedImmersion {A B : Scheme.{u}}
    {H : LineBundleClass A} {i : B ⟶ A} {n : ℕ} (flag : PolarizedCartierFlag H B i n) :
    IsClosedImmersion i := by
  induction flag with
  | base => infer_instance
  | cut _ I _ _ ih =>
    let := ih
    infer_instance

section Forms

variable (K : Type u) [Field K] {X Y : Scheme.{u}} (j : Y ⟶ X)
  [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K] [IsIntegral Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
  (hdim : topologicalKrullDim Y ≤ 2)

/-- The integral pairing of two line-bundle classes restricted to a surface section. -/
def slicedIntersectionForm :
    LinearMap.BilinForm ℤ (Additive (LineBundleClass X)) :=
  (Chow.classIntersectionForm K hdim).compl₁₂
    j.picardPullbackLinearMap j.picardPullbackLinearMap

@[simp]
theorem slicedIntersectionForm_apply (L M : LineBundleClass X) :
    slicedIntersectionForm K j hdim (Additive.ofMul L) (Additive.ofMul M) =
      Chow.classIntersectionNumber K Y (LineBundleClass.pullback j L)
        (LineBundleClass.pullback j M) := by
  simp [slicedIntersectionForm]

theorem slicedIntersectionForm_isSymm :
    (slicedIntersectionForm K j hdim).IsSymm :=
  ⟨fun L M ↦ (Chow.classIntersectionForm_isSymm K hdim).eq
    (j.picardPullbackLinearMap L) (j.picardPullbackLinearMap M)⟩

/-- The real extension of the pairing on the Picard group of the ambient scheme. -/
def realSlicedIntersectionForm : LinearMap.BilinForm ℝ (RealPicard X) :=
  (realSurfaceIntersectionForm (k := K) hdim).compl₁₂
    (j.picardPullbackLinearMap.baseChange ℝ) (j.picardPullbackLinearMap.baseChange ℝ)

@[simp]
theorem realSlicedIntersectionForm_class (L M : LineBundleClass X) :
    realSlicedIntersectionForm K j hdim (realPicardClass L) (realPicardClass M) =
      (slicedIntersectionForm K j hdim (Additive.ofMul L) (Additive.ofMul M) : ℝ) := by
  simp [realSlicedIntersectionForm, realPicardClass, zsmul_eq_mul]

/-- The pairing on the ambient real Picard group is symmetric. -/
theorem realSlicedIntersectionForm_isSymm :
    (realSlicedIntersectionForm K j hdim).IsSymm := by
  refine ⟨fun L M ↦ ?_⟩
  induction L using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hx, hy]
  | tmul x L =>
    induction M using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_left, hy, hz]
    | tmul y M =>
      simp only [realSlicedIntersectionForm, LinearMap.compl₁₂_apply,
        LinearMap.baseChange_tmul, realSurfaceIntersectionForm,
        LinearMap.BilinForm.baseChange_tmul, Chow.classIntersectionForm_apply,
        zsmul_eq_mul]
      rw [Chow.classIntersectionNumber_comm]
      ring

/-- Integral scaling of the restricted pairing implies the same identity over ℝ. -/
theorem realSlicedIntersectionForm_pullback (f : X ⟶ X) (q : ℕ)
    (hscale : ∀ L M : LineBundleClass X,
      slicedIntersectionForm K j hdim (Additive.ofMul (LineBundleClass.pullback f L))
        (Additive.ofMul (LineBundleClass.pullback f M)) =
        (q : ℤ) * slicedIntersectionForm K j hdim (Additive.ofMul L) (Additive.ofMul M))
    (L M : RealPicard X) :
    realSlicedIntersectionForm K j hdim (realPicardPullback f L) (realPicardPullback f M) =
      (q : ℝ) * realSlicedIntersectionForm K j hdim L M := by
  induction L using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left, hx, hy, mul_add]
  | tmul a x =>
    induction M using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right, hy, hz, mul_add]
    | tmul b y =>
      have S := hscale x.toMul y.toMul
      simp only [slicedIntersectionForm_apply] at S
      simp only [realSlicedIntersectionForm, LinearMap.compl₁₂_apply, realPicardPullback,
        LinearMap.baseChange_tmul, realSurfaceIntersectionForm,
        LinearMap.BilinForm.baseChange_tmul, Chow.classIntersectionForm_apply,
        Scheme.Hom.toMul_picardPullbackLinearMap_apply, zsmul_eq_mul, S,
        Int.cast_mul, Int.cast_natCast]
      ring

/-- Hodge nonpositivity relative to a reference class on the surface transfers to
the entire ambient real Picard group. -/
theorem realSlicedIntersectionForm_nonpos (T L : RealPicard X)
    (hodge : ∀ P : RealPicard Y,
      realSurfaceIntersectionForm (k := K) hdim P (j.picardPullbackLinearMap.baseChange ℝ T) = 0 →
      realSurfaceIntersectionForm (k := K) hdim P P ≤ 0)
    (horth : realSlicedIntersectionForm K j hdim L T = 0) :
    realSlicedIntersectionForm K j hdim L L ≤ 0 :=
  hodge _ horth

end Forms

section Naturality

open Scheme

variable {k : Type u} [Field k] {B A S C : Scheme.{u}}
  (b : B ⟶ Spec (.of k)) (a : A ⟶ Spec (.of k)) (g : S ⟶ Spec (.of k))
  (i : B ⟶ A) (hi : i ≫ a = b)

/-- The map of geometric second factors induced by the curve section. -/
def geometricCurveSection : pullback b g ⟶ pullback a g :=
  ((Over.pullback g).map (Over.homMk (U := Over.mk b) (V := Over.mk a) i hi)).left

@[reassoc (attr := simp)]
theorem geometricCurveSection_snd :
    geometricCurveSection b a g i hi ≫ pullback.snd a g = pullback.snd b g := by
  simp [geometricCurveSection]

@[reassoc (attr := simp)]
theorem geometricCurveSection_fst :
    geometricCurveSection b a g i hi ≫ pullback.fst a g = pullback.fst b g ≫ i := by
  simp [geometricCurveSection]

theorem geometricCurveSection_frobenius {p : ℕ} [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) :
    geometricCurveSection b a g i hi ≫ geometricQPowerFrobenius a g e he =
      geometricQPowerFrobenius b g e he ≫ geometricCurveSection b a g i hi := by
  apply pullback.hom_ext
  · simp only [Category.assoc, (isPullback_geometricQPowerFrobenius a g e he).w,
      (isPullback_geometricQPowerFrobenius b g e he).w_assoc, geometricCurveSection_fst,
      geometricCurveSection_fst_assoc, ← qPowerFrobenius_naturality k b a i e he]
  · simp

variable (c : C ⟶ S)

/-- The induced map from the product with the curve section into the full product. -/
def productCurveSection : pullback c (pullback.snd b g) ⟶ pullback c (pullback.snd a g) :=
  pullback.map c (pullback.snd b g) c (pullback.snd a g)
    (𝟙 C) (geometricCurveSection b a g i hi) (𝟙 S) (by simp) (by simp)

theorem productCurveSection_frobenius {p : ℕ} [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) (τ : C ⟶ C) (hτ : τ ≫ c = c) :
    productCurveSection b a g i hi c ≫
      twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
        hτ (geometricQPowerFrobenius_snd a g e he) =
    twistedProductEndomorphism c (pullback.snd b g) τ (geometricQPowerFrobenius b g e he)
        hτ (geometricQPowerFrobenius_snd b g e he) ≫ productCurveSection b a g i hi c := by
  apply pullback.hom_ext
  · simp [productCurveSection, twistedProductEndomorphism]
  · simpa [productCurveSection, twistedProductEndomorphism] using
      congrArg (pullback.snd c (pullback.snd b g) ≫ ·)
        (geometricCurveSection_frobenius b a g i hi e he)

end Naturality

section Scaling

open Scheme

variable {k K : Type u} [Field k] [Field K] {A B C : Scheme.{u}}
  (b : B ⟶ Spec (.of k)) (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (i : B ⟶ A) (hi : i ≫ a = b) (c : C ⟶ Spec (.of K))

local notation "Yₛ" => (pullback c (pullback.snd b g) : Scheme)
local notation "Xₛ" => (pullback c (pullback.snd a g) : Scheme)

private theorem sectionalFactorial (hdim : topologicalKrullDim Yₛ ≤ 2)
    [Smooth (pullback.fst c (pullback.snd b g) ≫ c)] (y : Yₛ) :
    UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) := by
  have : IsRegular Yₛ := IsRegular.of_smooth (pullback.fst c (pullback.snd b g) ≫ c)
  exact IsRegular.uniqueFactorizationMonoid_stalk y
    (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans hdim))

/-- Frobenius multiplies the intersection pairing computed on a finite-field curve
section by q. The ambient product has arbitrary dimension. -/
theorem slicedIntersectionForm_twisted_qPowerFrobenius
    (p : ℕ) [Fact p.Prime] [CharP k p] [SmoothOfRelativeDimension 1 b]
    (e : ℕ) (he : Nat.card k = p ^ e) (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    [IsIntegral Yₛ] [Smooth (pullback.fst c (pullback.snd b g) ≫ c)]
    (hproj : letI : Scheme.Over Yₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd b g) ≫ c⟩
             Scheme.IsProjectiveOver K (X := Yₛ))
    (hdim : topologicalKrullDim Yₛ ≤ 2) (L M : LineBundleClass Xₛ) :
    letI : Scheme.Over Yₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd b g) ≫ c⟩
    letI : Scheme.IsProjectiveOver K (X := Yₛ) := hproj
    letI : ∀ y : Yₛ, UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) :=
      sectionalFactorial b g c hdim
    let f := twistedProductEndomorphism c (pullback.snd a g) τ
      (geometricQPowerFrobenius a g e he) hτ (geometricQPowerFrobenius_snd a g e he)
    let j := productCurveSection b a g i hi c
    slicedIntersectionForm K j hdim
      (Additive.ofMul (LineBundleClass.pullback f L))
      (Additive.ofMul (LineBundleClass.pullback f M)) =
      (Nat.card k : ℤ) * slicedIntersectionForm K j hdim (Additive.ofMul L) (Additive.ofMul M) := by
  let : Scheme.Over Yₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd b g) ≫ c⟩
  let : Scheme.IsProjectiveOver K (X := Yₛ) := hproj
  let : ∀ y : Yₛ, UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) :=
    sectionalFactorial b g c hdim
  dsimp only
  rw [slicedIntersectionForm_apply, slicedIntersectionForm_apply]
  simp only [LineBundleClass.pullback_comp, productCurveSection_frobenius b a g i hi c e he τ hτ]
  simpa only [LineBundleClass.pullback_comp] using
    classIntersectionNumber_twisted_qPowerFrobenius c b g p e he τ hτ hproj hdim
    (LineBundleClass.pullback (productCurveSection b a g i hi c) L)
    (LineBundleClass.pullback (productCurveSection b a g i hi c) M)

/-- Frobenius scales the ambient real Picard pairing defined by a finite-field curve
section. The scale is q, independent of the dimension of the ambient product. -/
theorem realSlicedIntersectionForm_twisted_qPowerFrobenius
    (p : ℕ) [Fact p.Prime] [CharP k p] [SmoothOfRelativeDimension 1 b]
    (e : ℕ) (he : Nat.card k = p ^ e) (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    [IsIntegral Yₛ] [Smooth (pullback.fst c (pullback.snd b g) ≫ c)]
    (hproj : letI : Scheme.Over Yₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd b g) ≫ c⟩
             Scheme.IsProjectiveOver K (X := Yₛ))
    (hdim : topologicalKrullDim Yₛ ≤ 2) (L M : RealPicard Xₛ) :
    letI : Scheme.Over Yₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd b g) ≫ c⟩
    letI : Scheme.IsProjectiveOver K (X := Yₛ) := hproj
    letI : ∀ y : Yₛ, UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) :=
      sectionalFactorial b g c hdim
    let f := twistedProductEndomorphism c (pullback.snd a g) τ
      (geometricQPowerFrobenius a g e he) hτ (geometricQPowerFrobenius_snd a g e he)
    let j := productCurveSection b a g i hi c
    realSlicedIntersectionForm K j hdim (realPicardPullback f L) (realPicardPullback f M) =
      (Nat.card k : ℝ) * realSlicedIntersectionForm K j hdim L M := by
  let : Scheme.Over Yₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd b g) ≫ c⟩
  let : Scheme.IsProjectiveOver K (X := Yₛ) := hproj
  let : ∀ y : Yₛ, UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) :=
    sectionalFactorial b g c hdim
  exact realSlicedIntersectionForm_pullback K _ hdim _ _
    (slicedIntersectionForm_twisted_qPowerFrobenius b a g i hi c p e he τ hτ hproj hdim) L M

end Scaling

end

end GonalityDensity

#print axioms GonalityDensity.PolarizedCartierFlag.isClosedImmersion
#print axioms GonalityDensity.slicedIntersectionForm_isSymm
#print axioms GonalityDensity.realSlicedIntersectionForm_isSymm
#print axioms GonalityDensity.realSlicedIntersectionForm_nonpos
#print axioms GonalityDensity.slicedIntersectionForm_twisted_qPowerFrobenius

#print axioms GonalityDensity.realSlicedIntersectionForm_twisted_qPowerFrobenius
