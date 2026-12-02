import TauCeti.AlgebraicGeometry.Morphisms.ResidueFieldFactorization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Length
import Mathlib.Tactic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.Frobenius.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import TauCeti.FieldTheory.FunctionField.Gonality.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Section 4 of the gonality and minimum-density paper

Check this file using `lake env lean /path/to/Lemma43Intersection.lean` in a built Tau Ceti
checkout at commit `0f7badd622bda95ada899548faae284fd15f0cde` (Lean 4.37.0-rc1).

The file includes the numerical estimate of Lemma 4.3, Cartier ideal sheaf and product
Frobenius identities, local and surface intersection comparisons, the constant fiber
degree and numerical invariance of classes pulled back from the first factor in the surface case,
and pointwise uniqueness of effective divisors
below gonality in Lemmas 4.1 and 4.2.
-/

section

/-!
# The intersection estimate in Lemma 4.3

This file formalizes the bilinear-form estimate and local multiplicity inequality in
[Lower bounds for the gonality and the minimum density degree of modular curves]
(https://hexagonmath.org/2611.01082v1).

The Hodge-index assertion, the nonnegative self-intersection of the divisor, the action of
Frobenius on the intersection form, and the global formula relating the local contributions
to the mixed intersection number are explicit hypotheses. The global lower bound is derived
from the corresponding local length comparisons and nonnegative component weights.
-/

namespace GonalityDensity

open Finset

section Bilinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {B : LinearMap.BilinForm ℝ E}

private theorem mixed_sq_le_of_nonpos (hs : B.IsSymm) (W : Submodule ℝ E)
    (hW : ∀ x ∈ W, B x x ≤ 0) {X Y : E} (hX : X ∈ W) (hY : Y ∈ W) :
    B X Y ^ 2 ≤ B X X * B Y Y := by
  have hp (t : ℝ) : B X X * (t * t) + (2 * B X Y) * t + B Y Y ≤ 0 := by
    have hh := hW (t • X + Y) (W.add_mem (W.smul_mem t hX) hY)
    rw [B.add_left, B.add_right, B.add_right, B.smul_left, B.smul_right, B.smul_left,
      B.smul_right, hs.eq Y X] at hh
    linarith only [hh]
  have hd := discrim_le_zero_of_nonpos hp
  unfold discrim at hd
  nlinarith only [hd]

private theorem mixed_pairing_plane (hs : B.IsSymm) {V H X Y : E}
    (hVV : B V V = 0) (hHH : B H H = 0)
    (hXV : B X V = 0) (hXH : B X H = 0) (hYV : B Y V = 0) (hYH : B Y H = 0)
    (a b c d : ℝ) :
    B (a • V + b • H + X) (c • V + d • H + Y) =
      (a * d + b * c) * B V H + B X Y := by
  simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hVV, hHH,
    hs.eq V Y, hs.eq H Y, hs.eq H V, hXV, hXH, hYV, hYH, mul_zero, add_zero, zero_add]
  ring

/-- The upper bound for `(Z,u*Z)` in Lemma 4.3. The two fiber classes span a hyperbolic plane
for the symmetric form. The Hodge index theorem supplies `hindex` and the translation argument
supplies `hZZ` in the geometric application. -/
theorem mixed_intersection_le_of_numerical_pullback (hs : B.IsSymm) (u : E →ₗ[ℝ] E) {q b h M : ℝ}
    (hq : 0 < q) (hM : 0 < M) {V H Z : E}
    (hVV : B V V = 0) (hHH : B H H = 0) (hVH : B V H = M)
    (hZH : B Z H = b * M) (hZV : B Z V = h) (hZZ : 0 ≤ B Z Z)
    (hindex : ∀ X, B X V = 0 → B X H = 0 → B X X ≤ 0)
    (huV : ∀ A, B A (u V) = B A V) (huH : ∀ A, B A (u H) = q * B A H)
    (hu : ∀ X Y, B (u X) (u Y) = q * B X Y) :
    B Z (u Z) ≤ (Real.sqrt q + 1) ^ 2 * b * h := by
  let U := Z - b • V - (h / M) • H
  have hUV : B U V = 0 := by
    simp only [U, B.sub_left, B.smul_left, hZV, hVV, hs.eq H V, hVH, mul_zero, sub_zero]
    rw [div_mul_cancel₀ _ hM.ne', sub_self]
  have hUH : B U H = 0 := by
    simp [U, hZH, hVH, hHH]
  have hUuV : B (u U) V = 0 := by
    simpa only [huV, hUV, mul_zero] using hu U V
  have hUuH : B (u U) H = 0 := by
    have hp := hu U H
    rw [huH, hUH, mul_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hq.ne'
  have hdecomp : b • V + (h / M) • H + U = Z := by
    dsimp [U]
    abel
  have hpucomp : u Z = b • u V + (h / M) • u H + u U := by
    calc
      u Z = u (b • V + (h / M) • H + U) := congrArg u hdecomp.symm
      _ = _ := by simp only [map_add, map_smul]
  have hpull (A : E) :
      B A (u Z) = B A (b • V + (q * (h / M)) • H + u U) := by
    rw [hpucomp]
    simp only [B.add_right, B.smul_right, huV, huH]
    ring
  have hself : B Z Z = 2 * b * h + B U U := by
    calc
      B Z Z = B (b • V + (h / M) • H + U) (b • V + (h / M) • H + U) := by rw [hdecomp]
      _ = _ := by
        rw [mixed_pairing_plane hs hVV hHH hUV hUH hUV hUH, hVH]
        field_simp
        ring
  have hcross : B Z (u Z) = (q + 1) * b * h + B U (u U) := by
    calc
      B Z (u Z) = B (b • V + (h / M) • H + U) (b • V + (q * (h / M)) • H + u U) := by
        rw [hpull, hdecomp]
      _ = _ := by
        rw [mixed_pairing_plane hs hVV hHH hUV hUH hUuV hUuH, hVH]
        field_simp
  let W := LinearMap.ker (B V) ⊓ LinearMap.ker (B H)
  have hW (X : E) (hX : X ∈ W) : B X X ≤ 0 := by
    change B V X = 0 ∧ B H X = 0 at hX
    exact hindex X ((hs.eq X V).trans hX.1) ((hs.eq X H).trans hX.2)
  have hUW : U ∈ W := ⟨(hs.eq V U).trans hUV, (hs.eq H U).trans hUH⟩
  have huUW : u U ∈ W := ⟨(hs.eq V (u U)).trans hUuV, (hs.eq H (u U)).trans hUuH⟩
  have hsquare := mixed_sq_le_of_nonpos hs W hW hUW huUW
  rw [hu U U] at hsquare
  have hsqrt : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq.le
  have hcs : B U (u U) ≤ Real.sqrt q * (-B U U) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg q) (neg_nonneg.mpr (hindex U hUV hUH)))
    rw [mul_pow, hsqrt, neg_sq]
    convert hsquare using 1
    ring
  have hself_le : -B U U ≤ 2 * b * h := by linarith only [hself, hZZ]
  calc
    B Z (u Z) = (q + 1) * b * h + B U (u U) := hcross
    _ ≤ (q + 1) * b * h + Real.sqrt q * (2 * b * h) :=
      add_le_add_right (hcs.trans (mul_le_mul_of_nonneg_left hself_le (Real.sqrt_nonneg q))) _
    _ = (Real.sqrt q + 1) ^ 2 * b * h := by
      rw [add_sq, hsqrt]
      ring

/-- The final numerical comparison in Lemma 4.3. The geometric fiber argument provides
the lower bound `S * h ≤ B Z (u Z)`. -/
theorem agreement_count_le_of_numerical_pullback (hs : B.IsSymm) (u : E →ₗ[ℝ] E) {q b h M : ℝ} {S : ℕ}
    (hq : 0 < q) (hM : 0 < M) (hh : 0 < h) {V H Z : E}
    (hVV : B V V = 0) (hHH : B H H = 0) (hVH : B V H = M)
    (hZH : B Z H = b * M) (hZV : B Z V = h) (hZZ : 0 ≤ B Z Z)
    (hindex : ∀ X, B X V = 0 → B X H = 0 → B X X ≤ 0)
    (huV : ∀ A, B A (u V) = B A V) (huH : ∀ A, B A (u H) = q * B A H)
    (hu : ∀ X Y, B (u X) (u Y) = q * B X Y)
    (hfibers : (S : ℝ) * h ≤ B Z (u Z)) :
    (S : ℝ) ≤ (Real.sqrt q + 1) ^ 2 * b := by
  apply le_of_mul_le_mul_right _ hh
  exact hfibers.trans
    (mixed_intersection_le_of_numerical_pullback hs u hq hM hVV hHH hVH hZH hZV hZZ hindex huV huH hu)

/-- The upper intersection estimate when pullback identities hold for the classes themselves. -/
theorem mixed_intersection_le (hs : B.IsSymm) (u : E →ₗ[ℝ] E) {q b h M : ℝ}
    (hq : 0 < q) (hM : 0 < M) {V H Z : E}
    (hVV : B V V = 0) (hHH : B H H = 0) (hVH : B V H = M)
    (hZH : B Z H = b * M) (hZV : B Z V = h) (hZZ : 0 ≤ B Z Z)
    (hindex : ∀ X, B X V = 0 → B X H = 0 → B X X ≤ 0)
    (huV : u V = V) (huH : u H = q • H)
    (hu : ∀ X Y, B (u X) (u Y) = q * B X Y) :
    B Z (u Z) ≤ (Real.sqrt q + 1) ^ 2 * b * h := by
  apply mixed_intersection_le_of_numerical_pullback hs u hq hM hVV hHH hVH hZH hZV hZZ hindex
  · intro A
    rw [huV]
  · intro A
    rw [huH, B.smul_right]
  · exact hu

/-- The agreement count bound when pullback identities hold for the classes themselves. -/
theorem agreement_count_le (hs : B.IsSymm) (u : E →ₗ[ℝ] E) {q b h M : ℝ} {S : ℕ}
    (hq : 0 < q) (hM : 0 < M) (hh : 0 < h) {V H Z : E}
    (hVV : B V V = 0) (hHH : B H H = 0) (hVH : B V H = M)
    (hZH : B Z H = b * M) (hZV : B Z V = h) (hZZ : 0 ≤ B Z Z)
    (hindex : ∀ X, B X V = 0 → B X H = 0 → B X X ≤ 0)
    (huV : u V = V) (huH : u H = q • H)
    (hu : ∀ X Y, B (u X) (u Y) = q * B X Y)
    (hfibers : (S : ℝ) * h ≤ B Z (u Z)) :
    (S : ℝ) ≤ (Real.sqrt q + 1) ^ 2 * b := by
  apply le_of_mul_le_mul_right _ hh
  exact hfibers.trans (mixed_intersection_le hs u hq hM hVV hHH hVH hZH hZV hZZ hindex huV huH hu)

end Bilinear

/-- A finite sum of disjoint fiber contributions gives the lower bound used in Lemma 4.3. -/
theorem mul_card_le_of_fiber_contributions {ι : Type*} (s : Finset ι) {h mixed : ℝ}
    (weight : ι → ℝ) (hweight : ∀ x ∈ s, h ≤ weight x)
    (hmixed : ∑ x ∈ s, weight x ≤ mixed) :
    (s.card : ℝ) * h ≤ mixed := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hweight).trans hmixed

/-- If all components of `Z` have the same positive pair of degrees `(b,h)`, a
pullback preserving the first degree and multiplying the second by `q > 1` has no common
component with `Z`. The function `m` allows multiplicities in the pullback. -/
theorem disjoint_image_of_scaled_degrees {ι : Type*} (s : Set ι) (pullComponent : ι → ι)
    (degree₁ degree₂ m : ι → ℝ) {b h q : ℝ} (hb : 0 < b) (hh : 0 < h) (hq : 1 < q)
    (hdegree₁ : ∀ i ∈ s, degree₁ i = b) (hdegree₂ : ∀ i ∈ s, degree₂ i = h)
    (hpull₁ : ∀ i ∈ s, m i * degree₁ (pullComponent i) = degree₁ i)
    (hpull₂ : ∀ i ∈ s, m i * degree₂ (pullComponent i) = q * degree₂ i) :
    Disjoint s (pullComponent '' s) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ hp ⟨i, hi, rfl⟩
  have hfirst := hpull₁ i hi
  rw [hdegree₁ _ hp, hdegree₁ i hi, ← one_mul b] at hfirst
  have hm : m i = 1 := by
    apply mul_right_cancel₀ hb.ne'
    calc
      m i * b = b := by simpa only [one_mul] using hfirst
      _ = 1 * b := (one_mul _).symm
  have hsecond := hpull₂ i hi
  rw [hdegree₂ _ hp, hdegree₂ i hi, hm, one_mul] at hsecond
  nlinarith only [hsecond, mul_pos (sub_pos.mpr hq) hh]

/-- If `g` is a multiple of `f ^ q` modulo the fiber parameter `t`, with `q > 0`, then
the local intersection of `(f)` and `(g)` has multiplicity at least that of `(f,t)`. -/
theorem local_intersection_length_le {R : Type*} [CommRing R] {f g t c : R} {q : ℕ}
    (hq : 0 < q) (h : g - c * f ^ q ∈ Ideal.span ({t} : Set R)) :
    Module.length R (R ⧸ Ideal.span ({f, t} : Set R)) ≤
      Module.length R (R ⧸ Ideal.span ({f, g} : Set R)) := by
  let I : Ideal R := Ideal.span ({f, g} : Set R)
  let J : Ideal R := Ideal.span ({f, t} : Set R)
  have hf : f ∈ J := Ideal.subset_span (by simp)
  have hpow : f ^ q ∈ J := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [pow_succ]
    exact J.mul_mem_left _ hf
  have hmem : g - c * f ^ q ∈ J := by
    apply Ideal.span_mono (show ({t} : Set R) ⊆ {f, t} by simp) h
  have hg : g ∈ J := by
    convert J.add_mem hmem (J.mul_mem_left c hpow) using 1
    ring
  have hIJ : I ≤ J := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hf
    · exact hg
  exact Module.length_le_of_surjective (Submodule.factor hIJ) (Submodule.factor_surjective hIJ)

/-- The local multiplicity comparison implies the global lower bound once the
intersection number is known to dominate the sum of contributions from the selected fibers.
Here `weight` is the nonnegative degree of a component against the relevant power of `H`. -/
theorem mul_card_le_of_fiber_lengths {ι κ : Type*} {R : κ → Type*}
    [∀ i, CommRing (R i)] (s : Finset ι) (fiber : ι → Finset κ)
    (f g t c : ∀ i, R i) (weight : κ → ℝ) {q : ℕ} {h mixed : ℝ} (hq : 0 < q)
    (hnonneg : ∀ i, 0 ≤ weight i)
    (hcongr : ∀ i, g i - c i * f i ^ q ∈ Ideal.span ({t i} : Set (R i)))
    (hfinite : ∀ i, Module.length (R i) (R i ⧸ Ideal.span ({f i, g i} : Set (R i))) ≠ ⊤)
    (hdegree : ∀ x ∈ s, h ≤ ∑ i ∈ fiber x, weight i *
      (Module.length (R i) (R i ⧸ Ideal.span ({f i, t i} : Set (R i)))).toNat)
    (hmixed : (∑ x ∈ s, ∑ i ∈ fiber x, weight i *
      (Module.length (R i) (R i ⧸ Ideal.span ({f i, g i} : Set (R i)))).toNat) ≤ mixed) :
    (s.card : ℝ) * h ≤ mixed := by
  apply mul_card_le_of_fiber_contributions s _ _ hmixed
  intro x hx
  apply (hdegree x hx).trans
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnonneg i)
  exact_mod_cast ENat.toNat_le_toNat (local_intersection_length_le hq (hcongr i)) (hfinite i)

#print axioms mixed_intersection_le_of_numerical_pullback
#print axioms agreement_count_le_of_numerical_pullback
#print axioms mixed_intersection_le
#print axioms agreement_count_le
#print axioms mul_card_le_of_fiber_contributions
#print axioms disjoint_image_of_scaled_degrees
#print axioms local_intersection_length_le
#print axioms mul_card_le_of_fiber_lengths

end GonalityDensity

end

section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section Surface

/-- The Picard group with real coefficients. -/
abbrev RealPicard (X : Scheme.{u}) := ℝ ⊗[ℤ] Additive (LineBundleClass X)

/-- A line-bundle class, viewed as a vector in the real Picard group. -/
def realPicardClass {X : Scheme.{u}} (A : LineBundleClass X) : RealPicard X :=
  (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A

/-- Pullback on the real Picard group. -/
def realPicardPullback {X : Scheme.{u}} (f : X ⟶ X) : RealPicard X →ₗ[ℝ] RealPicard X :=
  f.picardPullbackLinearMap.baseChange ℝ

@[simp]
theorem realPicardPullback_class {X : Scheme.{u}} (f : X ⟶ X) (A : LineBundleClass X) :
    realPicardPullback f (realPicardClass A) = realPicardClass (LineBundleClass.pullback f A) := by
  simp [realPicardPullback, realPicardClass]

@[simp]
theorem realPicardClass_pow {X : Scheme.{u}} (A : LineBundleClass X) (q : ℕ) :
    realPicardClass (A ^ q) = (q : ℝ) • realPicardClass A := by
  unfold realPicardClass
  rw [ofMul_pow]
  change (TensorProduct.mk ℤ ℝ _ 1) (q • Additive.ofMul A) = _
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  rfl

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The real extension of Tau Ceti's integral surface intersection form. -/
abbrev realSurfaceIntersectionForm (hdim : topologicalKrullDim X ≤ 2) :
    LinearMap.BilinForm ℝ (RealPicard X) :=
  (Chow.classIntersectionForm k hdim).baseChange ℝ

@[simp]
theorem realSurfaceIntersectionForm_class (hdim : topologicalKrullDim X ≤ 2)
    (A D : LineBundleClass X) :
    realSurfaceIntersectionForm (k := k) hdim (realPicardClass A) (realPicardClass D) =
      (Chow.classIntersectionNumber k X A D : ℝ) := by
  simp [realSurfaceIntersectionForm, realPicardClass, zsmul_eq_mul]

private theorem realSurfaceIntersectionForm_pullback (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (q : ℕ)
    (hscale : ∀ A D, Chow.classIntersectionNumber k X
      (LineBundleClass.pullback f A) (LineBundleClass.pullback f D) =
        (q : ℤ) * Chow.classIntersectionNumber k X A D)
    (A D : RealPicard X) :
    realSurfaceIntersectionForm (k := k) hdim (realPicardPullback f A) (realPicardPullback f D) =
      (q : ℝ) * realSurfaceIntersectionForm (k := k) hdim A D := by
  induction A using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left, hx, hy, mul_add]
  | tmul a x =>
    induction D using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right, hy, hz, mul_add]
    | tmul b y =>
      simp only [realSurfaceIntersectionForm, realPicardPullback, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, Chow.classIntersectionForm_apply,
        Scheme.Hom.toMul_picardPullbackLinearMap_apply, zsmul_eq_mul, hscale, Int.cast_mul,
        Int.cast_natCast]
      ring

private theorem realSurfaceIntersectionForm_numericallyEquivalent (hdim : topologicalKrullDim X ≤ 2)
    {A D : LineBundleClass X} (h : Chow.NumericallyEquivalent k X A D) (L : RealPicard X) :
    realSurfaceIntersectionForm (k := k) hdim L (realPicardClass A) =
      realSurfaceIntersectionForm (k := k) hdim L (realPicardClass D) := by
  induction L using TensorProduct.inductionOn with
  | tmul a x =>
    simp [realSurfaceIntersectionForm, realPicardClass, h.classIntersectionNumber_left, zsmul_eq_mul]
  | add x y hx hy => simp [hx, hy]

/-- For a projective integral surface with factorial local rings, apply Lemma 4.3's numerical
estimate to Tau Ceti's Chow intersection pairing and the pullback of an actual morphism.
The Hodge index inequality and the geometric intersection inputs appear as hypotheses. -/
theorem agreement_count_le_surface (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X)
    {V H Z : LineBundleClass X} {q S : ℕ} {b h M : ℝ}
    (hq : 0 < q) (hM : 0 < M) (hh : 0 < h)
    (hVV : Chow.classIntersectionNumber k X V V = 0)
    (hHH : Chow.classIntersectionNumber k X H H = 0)
    (hVH : (Chow.classIntersectionNumber k X V H : ℝ) = M)
    (hZH : (Chow.classIntersectionNumber k X Z H : ℝ) = b * M)
    (hZV : (Chow.classIntersectionNumber k X Z V : ℝ) = h)
    (hZZ : 0 ≤ Chow.classIntersectionNumber k X Z Z)
    (hindex : ∀ A : RealPicard X,
      realSurfaceIntersectionForm (k := k) hdim A (realPicardClass V) = 0 →
      realSurfaceIntersectionForm (k := k) hdim A (realPicardClass H) = 0 →
      realSurfaceIntersectionForm (k := k) hdim A A ≤ 0)
    (hfV : Chow.NumericallyEquivalent k X (LineBundleClass.pullback f V) V)
    (hfH : LineBundleClass.pullback f H = H ^ q)
    (hf : ∀ A D, Chow.classIntersectionNumber k X
      (LineBundleClass.pullback f A) (LineBundleClass.pullback f D) =
        (q : ℤ) * Chow.classIntersectionNumber k X A D)
    (hfibers : (S : ℝ) * h ≤ (Chow.classIntersectionNumber k X Z
      (LineBundleClass.pullback f Z) : ℝ)) :
    (S : ℝ) ≤ (Real.sqrt q + 1) ^ 2 * b := by
  refine agreement_count_le_of_numerical_pullback (B := realSurfaceIntersectionForm (k := k) hdim)
    (LinearMap.BilinForm.isSymm_iff.mpr (LinearMap.BilinForm.IsSymm.baseChange ℝ
      (LinearMap.BilinForm.isSymm_iff.mp (Chow.classIntersectionForm_isSymm k hdim))))
    (realPicardPullback f)
    (by exact_mod_cast hq) hM hh (V := realPicardClass V) (H := realPicardClass H)
    (Z := realPicardClass Z) ?_ ?_ ?_ ?_ ?_ ?_ hindex ?_ ?_
    (realSurfaceIntersectionForm_pullback (k := k) hdim f q hf) ?_
  · simp [hVV]
  · simp [hHH]
  · simpa only [realSurfaceIntersectionForm_class] using hVH
  · simpa only [realSurfaceIntersectionForm_class] using hZH
  · simpa only [realSurfaceIntersectionForm_class] using hZV
  · simpa using hZZ
  · intro A
    rw [realPicardPullback_class]
    exact realSurfaceIntersectionForm_numericallyEquivalent hdim hfV A
  · intro A
    rw [realPicardPullback_class, hfH, realPicardClass_pow, LinearMap.BilinForm.smul_right]
  · simpa only [realPicardPullback_class, realSurfaceIntersectionForm_class] using hfibers

#print axioms agreement_count_le_surface

end Surface
end GonalityDensity

end

section

/-!
# Frobenius pullback and agreement fibers in Lemma 4.3

The Frobenius pullback of an effective Cartier divisor is its corresponding power. On an
agreement fiber, the intersection with the fiber is a closed subscheme of the intersection with
the other pullback. This gives the local multiplicity comparison directly for scheme stalks.
-/

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace GonalityDensity

universe u

noncomputable section

variable {X Y T : Scheme.{u}} {p : ℕ} [Fact p.Prime]

private theorem comap_frobenius_eq_pow {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hp : (p : Γ(X, ⊤)) = 0) : I.comap (X.frobenius p hp) = I ^ p := by
  have hstalk (x : X) :
      (I.comap (X.frobenius p hp)).stalkIdeal x = (I ^ p).stalkIdeal x := by
    obtain ⟨U, hx, a, _, ha⟩ := hI x
    have hu : U.val ≤ (X.frobenius p hp) ⁻¹ᵁ U.val := le_rfl
    have happ : (X.frobenius p hp).appLE U.val U.val hu a = a ^ p := by
      simp
    rw [(I.comap _).stalkIdeal_eq_map U x hx, (I ^ p).stalkIdeal_eq_map U x hx]
    rw [ideal_comap_of_le I (X.frobenius p hp) U U hu, ha, Ideal.map_span, Set.image_singleton,
      happ, ideal_pow, Pi.pow_apply, ha, Ideal.span_singleton_pow]
  exact le_antisymm (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hstalk x).le)
    (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hstalk x).ge)

/-- Iterating absolute Frobenius raises the ideal sheaf of an effective Cartier divisor to the
corresponding prime power. -/
theorem comap_iterateFrobenius_eq_pow {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hp : (p : Γ(X, ⊤)) = 0) (e : ℕ) :
    I.comap (X.iterateFrobenius p hp e) = I ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ e he =>
    rw [Scheme.iterateFrobenius_succ, comap_comp, comap_frobenius_eq_pow hI, comap_pow, he,
      ← pow_mul, Nat.pow_succ]

/-- Absolute Frobenius multiplies the Picard class of an effective Cartier divisor by the same
prime power, written multiplicatively. -/
theorem lineBundleClass_pullback_iterateFrobenius {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hp : (p : Γ(X, ⊤)) = 0) (e : ℕ) :
    LineBundleClass.pullback (X.iterateFrobenius p hp e)
      (LineBundleClass.mk hI.toInvertibleSheaf) =
      LineBundleClass.mk hI.toInvertibleSheaf ^ (p ^ e) := by
  have hpow := comap_iterateFrobenius_eq_pow hI hp e
  have hI' : (I.comap (X.iterateFrobenius p hp e)).IsEffectiveCartier :=
    hpow ▸ TauCeti.isEffectiveCartier_pow hI _
  rw [hI.pullback_mk_toInvertibleSheaf hI', ← LineBundleClass.mk_toInvertibleSheaf_pow hI]
  exact LineBundleClass.mk_toInvertibleSheaf_congr _ _ hpow

/-- Restriction of a descended divisor to an agreement fiber. The simultaneous geometric
Frobenius agrees after descent with the absolute Frobenius of the model. -/
theorem comap_fiber_agreement_eq_pow {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hp : (p : Γ(Y, ⊤)) = 0) (e : ℕ) (descent : X ⟶ Y) (u F : X ⟶ X)
    (hF : F ≫ descent = descent ≫ Y.iterateFrobenius p hp e) (fiber : T ⟶ X)
    (hagrees : fiber ≫ u = fiber ≫ F) :
    ((I.comap descent).comap u).comap fiber = ((I.comap descent).comap fiber) ^ (p ^ e) := by
  rw [← comap_comp, ← comap_comp, hagrees, Category.assoc, hF, ← Category.assoc,
    comap_comp, comap_iterateFrobenius_eq_pow hI, comap_pow, comap_comp]

omit [Fact p.Prime] in
/-- A positive power after restriction to a closed fiber implies scheme-theoretic containment
of the fiber intersection in the mixed intersection. -/
theorem mixed_ideal_le_fiber_ideal (I K J : X.IdealSheafData) {q : ℕ} (hq : 0 < q)
    (h : K.comap J.subschemeι = (I.comap J.subschemeι) ^ q) :
    I ⊔ K ≤ I ⊔ J := by
  have hK : K ⊔ J = I ^ q ⊔ J := by
    calc
      K ⊔ J = (K.comap J.subschemeι).map J.subschemeι := by simp
      _ = ((I ^ q).comap J.subschemeι).map J.subschemeι := by rw [h, comap_pow]
      _ = I ^ q ⊔ J := by rw [map_comap_of_isClosedImmersion, ker_subschemeι]
  exact sup_le le_sup_left (le_sup_left.trans (hK.le.trans
    (sup_le_sup_right (I.pow_le_self hq.ne') J)))

/-- The ambient stalk length of the intersection of two closed subschemes. -/
noncomputable def stalkIntersectionLength (I K : X.IdealSheafData) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ (I ⊔ K).stalkIdeal x)

omit [Fact p.Prime] in
/-- At every point, the quotient-module length of the mixed intersection bounds that of the
fiber intersection. -/
theorem mixed_stalkIntersectionLength_ge_fiber (I K J : X.IdealSheafData) {q : ℕ} (hq : 0 < q)
    (h : K.comap J.subschemeι = (I.comap J.subschemeι) ^ q) (x : X) :
    stalkIntersectionLength I J x ≤ stalkIntersectionLength I K x := by
  have hle := stalkIdeal_mono (mixed_ideal_le_fiber_ideal I K J hq h) x
  exact Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- On a closed fiber of agreement with Frobenius, the actual stalk lengths of the intersection
with the Frobenius-twisted divisor are at least those of the intersection with the fiber. -/
theorem agreement_fiber_stalkIntersectionLength_le {I₀ : Y.IdealSheafData} (hI : I₀.IsEffectiveCartier)
    (hp : (p : Γ(Y, ⊤)) = 0) (e : ℕ) (descent : X ⟶ Y) (u F : X ⟶ X)
    (hF : F ≫ descent = descent ≫ Y.iterateFrobenius p hp e) (J : X.IdealSheafData)
    (hagrees : J.subschemeι ≫ u = J.subschemeι ≫ F) (x : X) :
    stalkIntersectionLength (I₀.comap descent) J x ≤
      stalkIntersectionLength (I₀.comap descent) ((I₀.comap descent).comap u) x :=
  mixed_stalkIntersectionLength_ge_fiber _ _ _ (pow_pos (Fact.out : p.Prime).pos _)
    (comap_fiber_agreement_eq_pow hI hp e descent u F hF J.subschemeι hagrees) x

#print axioms comap_iterateFrobenius_eq_pow
#print axioms lineBundleClass_pullback_iterateFrobenius
#print axioms comap_fiber_agreement_eq_pow
#print axioms mixed_ideal_le_fiber_ideal
#print axioms mixed_stalkIntersectionLength_ge_fiber
#print axioms agreement_fiber_stalkIntersectionLength_le

end
end GonalityDensity

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (LineBundleClass)

namespace GonalityDensity

universe u

noncomputable section

variable {S C A : Scheme.{u}} (c : C ⟶ S) (a : A ⟶ S)

/-- A product of two endomorphisms over the same base. -/
def productEndomorphism (v : C ⟶ C) (w : A ⟶ A) (hv : v ≫ c = c) (hw : w ≫ a = a) :
    pullback c a ⟶ pullback c a :=
  pullback.map c a c a v w (𝟙 S) (by simp [hv]) (by simp [hw])

/-- The fiber of the product over a section of its first factor. -/
def productFiber (x : S ⟶ C) (hx : x ≫ c = 𝟙 S) : A ⟶ pullback c a :=
  pullback.lift (a ≫ x) (𝟙 A) (by simp [hx])

/-- The constructed product fiber is the scheme-theoretic fiber of the first projection. -/
theorem isPullback_productFiber (x : S ⟶ C) (hx : x ≫ c = 𝟙 S) :
    IsPullback (productFiber c a x hx) a (pullback.fst c a) x := by
  have hw : productFiber c a x hx ≫ pullback.fst c a = a ≫ x := by simp [productFiber]
  have hbase (cone : PullbackCone (pullback.fst c a) x) :
      cone.fst ≫ pullback.snd c a ≫ a = cone.snd := by
    rw [← pullback.condition, ← Category.assoc, cone.condition, Category.assoc, hx, Category.comp_id]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw (fun s ↦ s.fst ≫ pullback.snd c a) ?_ ?_ ?_
  · intro cone
    apply pullback.hom_ext
    · simp only [Category.assoc, productFiber, pullback.lift_fst]
      rw [← Category.assoc cone.fst (pullback.snd c a) (a ≫ x), Category.assoc,
        ← Category.assoc (pullback.snd c a) a x]
      rw [← Category.assoc, hbase cone, ← cone.condition]
    · simp [productFiber]
  · intro cone
    exact (Category.assoc _ _ _).trans (hbase cone)
  · intro cone m hm _
    calc
      m = m ≫ productFiber c a x hx ≫ pullback.snd c a := by simp [productFiber]
      _ = cone.fst ≫ pullback.snd c a := by rw [← Category.assoc, hm]

theorem productFiber_isClosedImmersion [IsSeparated c] (x : S ⟶ C) (hx : x ≫ c = 𝟙 S) :
    IsClosedImmersion (productFiber c a x hx) :=
  (productFiber c a x hx).isClosedImmersion_of_comp_eq_id
    (f := pullback.snd c a) (by simp [productFiber])

/-- Distinct points on the first factor give disjoint closed fibers on the product over a field. -/
theorem disjoint_productFiber_support_of_point_ne [Subsingleton S] [IsSeparated c]
    (x y : S ⟶ C) (hx : x ≫ c = 𝟙 S) (hy : y ≫ c = 𝟙 S) (s : S) (hxy : x s ≠ y s) :
    Disjoint (((productFiber c a x hx).ker.support) : Set (pullback c a : Scheme.{u}))
      (((productFiber c a y hy).ker.support) : Set (pullback c a : Scheme.{u})) := by
  let jx := productFiber c a x hx
  let jy := productFiber c a y hy
  have : IsClosedImmersion jx := productFiber_isClosedImmersion c a x hx
  have : IsClosedImmersion jy := productFiber_isClosedImmersion c a y hy
  change Disjoint (jx.ker.support : Set (pullback c a : Scheme.{u}))
    (jy.ker.support : Set (pullback c a : Scheme.{u}))
  rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, jx.isClosedEmbedding.isClosed_range.closure_eq,
    jy.isClosedEmbedding.isClosed_range.closure_eq]
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨α, hxα⟩ ⟨β, hyβ⟩
  apply hxy
  have h (r : S ⟶ C) (hr : r ≫ c = 𝟙 S) (γ : A) :
      pullback.fst c a (productFiber c a r hr γ) = r s := by
    rw [← Scheme.Hom.comp_apply]
    simp only [productFiber, pullback.lift_fst, Scheme.Hom.comp_apply]
    exact congrArg r (Subsingleton.elim _ _)
  exact (h x hx α).symm.trans ((congrArg (pullback.fst c a) (hxα.trans hyβ.symm)).trans (h y hy β))

theorem productEndomorphism_agrees_on_fiber (x : S ⟶ C) (hx : x ≫ c = 𝟙 S)
    (v v' : C ⟶ C) (w : A ⟶ A) (hv : v ≫ c = c) (hv' : v' ≫ c = c) (hw : w ≫ a = a)
    (h : x ≫ v = x ≫ v') :
    productFiber c a x hx ≫ productEndomorphism c a v w hv hw =
      productFiber c a x hx ≫ productEndomorphism c a v' w hv' hw := by
  apply pullback.hom_ext
  · simp [productFiber, productEndomorphism, h]
  · simp [productFiber, productEndomorphism]

theorem productEndomorphism_pullback_second (v : C ⟶ C) (w : A ⟶ A)
    (hv : v ≫ c = c) (hw : w ≫ a = a) (L : LineBundleClass A) :
    LineBundleClass.pullback (productEndomorphism c a v w hv hw)
        (LineBundleClass.pullback (pullback.snd c a) L) =
      LineBundleClass.pullback (pullback.snd c a) (LineBundleClass.pullback w L) := by
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  simp [productEndomorphism]

section BaseChange

open Scheme

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
variable {C₀ A₀ B : Scheme.{u}}
variable (c₀ : C₀ ⟶ Spec (CommRingCat.of k)) (a₀ : A₀ ⟶ Spec (CommRingCat.of k))
variable (g : B ⟶ Spec (CommRingCat.of k))
variable (e : ℕ) (he : Nat.card k = p ^ e)

/-- Frobenius on a base-changed scheme, as the pullback of the original finite-field Frobenius. -/
def baseChangedFrobenius {D : Scheme.{u}} (d : D ⟶ Spec (CommRingCat.of k)) :
    pullback d g ⟶ pullback d g :=
  pullback.map d g d g (qPowerFrobenius k d e he) (𝟙 B) (𝟙 _)
    (by simp) (by simp)

@[reassoc (attr := simp)]
theorem baseChangedFrobenius_fst {D : Scheme.{u}} (d : D ⟶ Spec (CommRingCat.of k)) :
    baseChangedFrobenius g e he d ≫ pullback.fst d g =
      pullback.fst d g ≫ qPowerFrobenius k d e he := by
  simp [baseChangedFrobenius]

@[reassoc (attr := simp)]
theorem baseChangedFrobenius_snd {D : Scheme.{u}} (d : D ⟶ Spec (CommRingCat.of k)) :
    baseChangedFrobenius g e he d ≫ pullback.snd d g = pullback.snd d g := by
  simp [baseChangedFrobenius]

/-- The finite-field Frobenius multiplies the class of a descended Cartier divisor by its
prime power, after any base change. -/
theorem baseChangedFrobenius_pullback_cartier_class {A : Scheme.{u}}
    (a : A ⟶ Spec (CommRingCat.of k)) {I : A.IdealSheafData} (hI : I.IsEffectiveCartier) :
    LineBundleClass.pullback (baseChangedFrobenius g e he a)
        (LineBundleClass.pullback (pullback.fst a g)
          (LineBundleClass.mk hI.toInvertibleSheaf)) =
      (LineBundleClass.pullback (pullback.fst a g)
        (LineBundleClass.mk hI.toInvertibleSheaf)) ^ (p ^ e) := by
  rw [LineBundleClass.pullback_comp, baseChangedFrobenius_fst, ← LineBundleClass.pullback_comp,
    qPowerFrobenius_eq_iterated, lineBundleClass_pullback_iterateFrobenius,
    LineBundleClass.pullback_pow]

/-- The class of a descended effective Cartier polarization on the second factor scales by
the Frobenius prime power under the twisted product map. -/
theorem product_pullback_polarization {I : A₀.IdealSheafData} (hI : I.IsEffectiveCartier)
    (τ : pullback c₀ g ⟶ pullback c₀ g) (hτ : τ ≫ pullback.snd c₀ g = pullback.snd c₀ g) :
    let pr := pullback.snd (pullback.snd c₀ g) (pullback.snd a₀ g)
    let H := LineBundleClass.pullback pr (LineBundleClass.pullback (pullback.fst a₀ g)
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)
    LineBundleClass.pullback
      (productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
        τ (baseChangedFrobenius g e he a₀) hτ (baseChangedFrobenius_snd g e he a₀)) H =
      H ^ (p ^ e) := by
  dsimp only
  rw [productEndomorphism_pullback_second]
  simp only [LineBundleClass.pullback_inv, baseChangedFrobenius_pullback_cartier_class,
    LineBundleClass.pullback_pow, inv_pow]

/-- The descent map from the product of the base changes to the original product. -/
def productDescent :
    pullback (pullback.snd c₀ g) (pullback.snd a₀ g) ⟶ pullback c₀ a₀ :=
  pullback.map _ _ c₀ a₀ (pullback.fst c₀ g) (pullback.fst a₀ g) g
    (pullback.condition.symm) (pullback.condition.symm)

theorem productDescent_frobenius :
    productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
      (baseChangedFrobenius g e he c₀) (baseChangedFrobenius g e he a₀)
      (baseChangedFrobenius_snd g e he c₀) (baseChangedFrobenius_snd g e he a₀)
        ≫ productDescent c₀ a₀ g =
      productDescent c₀ a₀ g ≫ (pullback c₀ a₀).iterateFrobenius p
        (natCast_eq_zero_of_hom (pullback.fst c₀ a₀ ≫ c₀)
          (natCast_spec_eq_zero (CommRingCat.of k))) e := by
  rw [iterateFrobenius_pullback c₀ a₀ p (natCast_spec_eq_zero (CommRingCat.of k)) e]
  apply pullback.hom_ext
  · simp [productEndomorphism, productDescent, qPowerFrobenius_eq_iterated]
  · simp [productEndomorphism, productDescent, qPowerFrobenius_eq_iterated]

variable [IsSeparated c₀]

/-- The local length comparison on the actual product after base change from a finite field.
The first-factor endomorphism agrees with Frobenius at the specified section. -/
theorem product_agreement_fiber_stalkIntersectionLength_le {I : (pullback c₀ a₀).IdealSheafData}
    (hI : I.IsEffectiveCartier)
    (τ : pullback c₀ g ⟶ pullback c₀ g) (hτ : τ ≫ pullback.snd c₀ g = pullback.snd c₀ g)
    (x : B ⟶ pullback c₀ g) (hx : x ≫ pullback.snd c₀ g = 𝟙 B)
    (h : x ≫ τ = x ≫ baseChangedFrobenius g e he c₀)
    (z : ↥(pullback (pullback.snd c₀ g) (pullback.snd a₀ g))) :
    let J := (productFiber (pullback.snd c₀ g) (pullback.snd a₀ g) x hx).ker
    let Z := I.comap (productDescent c₀ a₀ g)
    let u := productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
      τ (baseChangedFrobenius g e he a₀) hτ (baseChangedFrobenius_snd g e he a₀)
    stalkIntersectionLength Z J z ≤ stalkIntersectionLength Z (Z.comap u) z := by
  let j := productFiber (pullback.snd c₀ g) (pullback.snd a₀ g) x hx
  have hclosed : IsClosedImmersion j := productFiber_isClosedImmersion _ _ _ _
  let F := productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
    (baseChangedFrobenius g e he c₀) (baseChangedFrobenius g e he a₀)
    (baseChangedFrobenius_snd g e he c₀) (baseChangedFrobenius_snd g e he a₀)
  let u := productEndomorphism (pullback.snd c₀ g) (pullback.snd a₀ g)
    τ (baseChangedFrobenius g e he a₀) hτ (baseChangedFrobenius_snd g e he a₀)
  have hagrees : j ≫ u = j ≫ F := productEndomorphism_agrees_on_fiber _ _ _ _ _ _ _ _ _ _ h
  have hagrees' : j.ker.subschemeι ≫ u = j.ker.subschemeι ≫ F := by
    rw [← cancel_epi j.toImage, j.toImage_imageι_assoc, j.toImage_imageι_assoc]
    exact hagrees
  exact agreement_fiber_stalkIntersectionLength_le hI _ e _ u F
    (productDescent_frobenius c₀ a₀ g e he) j.ker hagrees' z

#print axioms isPullback_productFiber
#print axioms disjoint_productFiber_support_of_point_ne
#print axioms product_pullback_polarization
#print axioms product_agreement_fiber_stalkIntersectionLength_le

end BaseChange
end
end GonalityDensity

end

section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped BigOperators

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k]

/-- The residue-degree-weighted ambient stalk length at a point of the first divisor. -/
def weightedSurfaceStalkOrder (I L : X.IdealSheafData) (y : I.subscheme) : ℤ :=
  ((I.subscheme ↘ Spec (.of k)).residueDegree y : ℤ) *
    (stalkIntersectionLength I L (I.subschemeι y)).toNat

private theorem classIntersection_eq_finsum_weightedSurface
    {I L : X.IdealSheafData} (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (hL : L.IsEffectiveCartier)
    (hLI : (L.comap I.subschemeι).IsEffectiveCartier) :
    Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hL.toInvertibleSheaf)⁻¹ =
      ∑ᶠ y : I.subscheme, weightedSurfaceStalkOrder (k := k) I L y := by
  rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum k I hI hdim hL hLI]
  apply finsum_congr
  intro y
  rw [weightedSurfaceStalkOrder, stalkIntersectionLength, stalkIdeal_sup, sup_comm]

private theorem stalkIntersectionLength_eq_length_restrict
    (I K : X.IdealSheafData) (y : I.subscheme) :
    stalkIntersectionLength I K (I.subschemeι y) =
      Module.length (I.subscheme.presheaf.stalk y)
        (I.subscheme.presheaf.stalk y ⧸ (K.comap I.subschemeι).stalkIdeal y) := by
  rw [stalkIntersectionLength, stalkIdeal_sup, sup_comm, stalkIdeal_comap,
    Ideal.length_quotient_map_of_surjective _ (I.subschemeι.stalkMap_surjective y),
    Scheme.Hom.ker_stalkMap_of_isClosedImmersion, I.ker_subschemeι]

private theorem stalkIntersectionLength_ne_top_of_proper_intersection
    (I K : X.IdealSheafData) (hdim : topologicalKrullDim I.subscheme ≤ 1)
    [IsLocallyNoetherian I.subscheme] (hKI : (K.comap I.subschemeι).IsEffectiveCartier)
    (y : I.subscheme) : stalkIntersectionLength I K (I.subschemeι y) ≠ ⊤ := by
  let D := K.comap I.subschemeι
  by_cases hy : y ∈ D.support
  · have : IsLocallyArtinian D.subscheme := hKI.isLocallyArtinian_subscheme hdim
    obtain ⟨z, rfl⟩ : y ∈ Set.range D.subschemeι := by rwa [range_subschemeι]
    have hker := congrArg (fun L : X.IdealSheafData ↦
      L.stalkIdeal (I.subschemeι (D.subschemeι z))) I.ker_subschemeι
    rw [stalkIntersectionLength, stalkIdeal_sup, sup_comm, ← hker,
      ← length_stalk_subscheme_comap K I.subschemeι z]
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (X := D.subscheme)
      (TopologicalSpace.Opens.mem_top z)
    let := D.subscheme.presheaf.algebra_section_stalk ⟨z, hzV⟩
    have := hV.isLocalization_stalk ⟨z, hzV⟩
    have : IsArtinianRing Γ(D.subscheme, V) :=
      IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨V, hV⟩
    have : IsArtinianRing (D.subscheme.presheaf.stalk z) :=
      IsArtinianRing.localization_artinian (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl _
    exact Module.length_ne_top_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  · have htop : D.stalkIdeal y = ⊤ := by
      by_contra h
      exact hy ((D.mem_support_iff_stalkIdeal_ne_top y).mpr h)
    rw [stalkIntersectionLength_eq_length_restrict, show K.comap I.subschemeι = D from rfl, htop]
    simp

private theorem finite_support_weightedSurfaceStalkOrder
    (I K : X.IdealSheafData) [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (hKI : (K.comap I.subschemeι).IsEffectiveCartier) :
    (Function.support (weightedSurfaceStalkOrder (k := k) I K)).Finite := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have : IsFinite ((K.comap I.subschemeι).subschemeι ≫ I.subscheme ↘ Spec (.of k)) :=
    hKI.isFinite_subschemeι_comp
  refine (finite_support_length_stalkIdeal (K.comap I.subschemeι)
    (I.subscheme ↘ Spec (.of k))).subset ?_
  intro y hy hzero
  exact hy (by simp [weightedSurfaceStalkOrder, stalkIntersectionLength_eq_length_restrict, hzero])

omit [X.IsProjectiveOver k] in
private theorem mem_support_of_weightedSurfaceStalkOrder_ne_zero
    {I K : X.IdealSheafData} {y : I.subscheme}
    (h : weightedSurfaceStalkOrder (k := k) I K y ≠ 0) : I.subschemeι y ∈ K.support := by
  by_contra hnot
  have htop : K.stalkIdeal (I.subschemeι y) = ⊤ := by
    by_contra hne
    exact hnot ((K.mem_support_iff_stalkIdeal_ne_top _).mpr hne)
  exact h (by simp [weightedSurfaceStalkOrder, stalkIntersectionLength, stalkIdeal_sup, htop])

/-- Add the intersections with disjoint closed fibers on an actual projective surface. Under
properness of the intersections, the resulting bound is expressed
directly in the Chow intersection pairing. -/
theorem sum_fiber_intersection_le_surface_mixed
    {I K : X.IdealSheafData} (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (hK : K.IsEffectiveCartier)
    (hKI : (K.comap I.subschemeι).IsEffectiveCartier)
    {ι : Type*} (s : Finset ι) (J : ι → X.IdealSheafData)
    (hJ : ∀ i, (J i).IsEffectiveCartier)
    (hJI : ∀ i ∈ s, ((J i).comap I.subschemeι).IsEffectiveCartier)
    {q : ℕ} (hq : 0 < q)
    (hcompat : ∀ i ∈ s, K.comap (J i).subschemeι = (I.comap (J i).subschemeι) ^ q)
    (hdisjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint ((J i).support : Set X) ((J j).support : Set X)) :
    (∑ i ∈ s, Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk (hJ i).toInvertibleSheaf)⁻¹) ≤
      Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hK.toInvertibleSheaf)⁻¹ := by
  classical
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian (I.subscheme ↘ Spec (.of k))
  have hfinite := stalkIntersectionLength_ne_top_of_proper_intersection I K hdim hKI
  have hsupport := finite_support_weightedSurfaceStalkOrder (k := k) I K hdim hKI
  let W := weightedSurfaceStalkOrder (k := k) I K
  let WJ := fun i ↦ weightedSurfaceStalkOrder (k := k) I (J i)
  have hpoint (i) (hi : i ∈ s) (y : I.subscheme) : WJ i y ≤ W y := by
    unfold W WJ weightedSurfaceStalkOrder
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    exact_mod_cast ENat.toNat_le_toNat
      (mixed_stalkIntersectionLength_ge_fiber I K (J i) hq (hcompat i hi) (I.subschemeι y)) (hfinite y)
  have hzero (i) (y : I.subscheme) : 0 ≤ WJ i y := by
    unfold WJ weightedSurfaceStalkOrder
    positivity
  have hwzero (y : I.subscheme) : 0 ≤ W y := by
    unfold W weightedSurfaceStalkOrder
    positivity
  let points := hsupport.toFinset
  have hpoints (i) (hi : i ∈ s) : Function.support (WJ i) ⊆ points := by
    intro y hy
    change y ∈ points
    apply hsupport.mem_toFinset.mpr
    have hy' : 0 < WJ i y := lt_of_le_of_ne (hzero i y) (Ne.symm hy)
    exact (hy'.trans_le (hpoint i hi y)).ne'
  have hsum (y : I.subscheme) : ∑ i ∈ s, WJ i y ≤ W y := by
    by_cases hy : ∃ i ∈ s, WJ i y ≠ 0
    · obtain ⟨i, hi, hinz⟩ := hy
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact hpoint i hi y
      · intro j hj hne
        by_contra hjnz
        exact Set.disjoint_left.mp (hdisjoint j hj i hi hne)
          (mem_support_of_weightedSurfaceStalkOrder_ne_zero (k := k) hjnz)
          (mem_support_of_weightedSurfaceStalkOrder_ne_zero (k := k) hinz)
    · have hz : ∀ i ∈ s, WJ i y = 0 := by simpa using hy
      rw [Finset.sum_eq_zero hz]
      exact hwzero y
  have hleft : (∑ i ∈ s, Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk (hJ i).toInvertibleSheaf)⁻¹) = ∑ i ∈ s, ∑ y ∈ points, WJ i y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [classIntersection_eq_finsum_weightedSurface hI hdim (hJ i) (hJI i hi)]
    exact finsum_eq_sum_of_support_subset (WJ i) (hpoints i hi)
  rw [hleft, Finset.sum_comm,
    classIntersection_eq_finsum_weightedSurface hI hdim hK hKI]
  have hright : (∑ᶠ y, W y) = ∑ y ∈ points, W y :=
    finsum_eq_sum_of_support_subset W (fun _ hy ↦ hsupport.mem_toFinset.mpr hy)
  rw [hright]
  exact Finset.sum_le_sum fun y _ ↦ hsum y

#print axioms sum_fiber_intersection_le_surface_mixed

end
end GonalityDensity

end

section

/-!
# Uniqueness of low-degree divisors in Lemmas 4.1 and 4.2

A complete linear system of an effective divisor of degree strictly below the gonality consists
of that divisor alone. The proof works over any ground field.
-/

open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The gonality bounds the degree of either of two distinct, linearly equivalent effective
divisors. In particular no assumption on the constant field is needed. -/
theorem effective_eq_of_linearlyEquivalent_of_degree_lt_gonality (hF : IsFunctionField k F)
    {D E : Divisor k F} (hD : 0 ≤ D) (hE : 0 ≤ E) (hdegree : Divisor.degree D < gonality k F)
    (hlin : (Place.orderSystem hF).LinearlyEquivalent D E) : D = E := by
  by_contra hne
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin.symm
  have htrans : Transcendental k (z : F) := by
    intro hzalg
    exact hne (sub_eq_zero.mp (hz.symm.trans
      (Divisor.principal_eq_zero_of_isAlgebraic hF hzalg))).symm
  have hpole : Divisor.poles hF z ≤ D := by
    intro P
    change (Divisor.poles hF z).coeff P ≤ D.coeff P
    rw [Divisor.coeff_poles]
    have hzP : P.ord (z : F) = E.coeff P - D.coeff P := by
      rw [← Divisor.coeff_principal hF z, hz, WeilDivisor.coeff_sub]
    rw [hzP]
    refine sup_le ?_ (WeilDivisor.coeff_le_coeff hD P)
    have hE' : 0 ≤ E.coeff P := WeilDivisor.coeff_le_coeff hE P
    omega
  have hle := Divisor.degree_le_of_le hpole
  rw [Divisor.degree_poles hF z htrans] at hle
  exact (not_le_of_gt hdegree)
    ((Int.ofNat_le.mpr (gonality_le_finrank_adjoin htrans)).trans hle)

/-- The complete linear system through an effective divisor of degree below gonality is a
singleton. This is the uniqueness input in Lemmas 4.1 and 4.2. -/
theorem completeLinearSystem_eq_singleton_of_degree_lt_gonality (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : 0 ≤ D) (hdegree : Divisor.degree D < gonality k F) :
    (Place.orderSystem hF).completeLinearSystem D = {D} := by
  ext E
  rw [(Place.orderSystem hF).mem_completeLinearSystem, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hE, hlin⟩
    exact (effective_eq_of_linearlyEquivalent_of_degree_lt_gonality hF hD hE hdegree hlin).symm
  · rintro rfl
    exact ⟨hD, WeilDivisor.OrderSystem.LinearlyEquivalent.refl _ _⟩

/-- The divisor-class map is injective on effective divisors whose degree is less than the
gonality. -/
theorem divisorClass_injOn_low_degree_effective (hF : IsFunctionField k F) :
    Set.InjOn (Place.orderSystem hF).divisorClass
      {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D < gonality k F} := by
  intro D hD E hE hclass
  exact effective_eq_of_linearlyEquivalent_of_degree_lt_gonality hF hD.1 hE.1 hD.2 <|
    ((Place.orderSystem hF).divisorClass_eq_iff).mp hclass

#print axioms effective_eq_of_linearlyEquivalent_of_degree_lt_gonality
#print axioms completeLinearSystem_eq_singleton_of_degree_lt_gonality
#print axioms divisorClass_injOn_low_degree_effective

end

section Curve

open CategoryTheory AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [Smooth (X ↘ Spec (.of k))]

local instance : ∀ y : CodimensionOnePoint X,
    IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  isDiscreteValuationRing_stalk_of_smooth k

/-- On a smooth proper curve, the map sending an effective divisor to its line-bundle class is
injective below the gonality. This is the pointwise uniqueness used in Section 4. -/
theorem lineBundleClass_injOn_low_degree_effective :
    letI : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
    Set.InjOn (SchemeWeilDivisor.toLineBundleClass (Scheme.IsCurveOver.coheight_le_one (k := k)))
      {D : SchemeWeilDivisor X | 0 ≤ D ∧
        SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) D < gonality k X.functionField} := by
  let : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  intro D hD E hE hclass
  let hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let hex := Scheme.IsCurveOver.valuativeCriterion_existence k X
  let hF : IsFunctionField k X.functionField := Scheme.IsCurveOver.isFunctionField (k := k)
  have hlin := (SchemeWeilDivisor.toLineBundleClass_eq_iff hdim).mp hclass
  apply (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).injective
  refine effective_eq_of_linearlyEquivalent_of_degree_lt_gonality hF ?_ ?_ ?_ ?_
  · exact (SchemeWeilDivisor.equivFunctionFieldDivisor_nonneg_iff hex hdim).mpr hD.1
  · exact (SchemeWeilDivisor.equivFunctionFieldDivisor_nonneg_iff hex hdim).mpr hE.1
  · simpa only [SchemeWeilDivisor.degree_equivFunctionFieldDivisor] using hD.2
  · exact (SchemeWeilDivisor.linearlyEquivalent_equivFunctionFieldDivisor_iff hex hdim hF).mpr hlin

#print axioms lineBundleClass_injOn_low_degree_effective

end Curve
end GonalityDensity

end

section

/-!
# Constant finite fiber degree for the integral curve case

In the surface case of Lemma 4.3, the divisor dominating the first factor can be an integral
curve. Its projection is finite and flat, so all fibers have the same scheme-theoretic degree.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

section

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [hX : X.IsCurveOver k] [hY : Y.IsCurveOver k]
  (f : X ⟶ Y) [hf : f.IsOver (Spec (.of k))] [hdom : IsDominant f]

include hX hY hf hdom in
/-- A dominant morphism of proper integral curves over a field is finite. -/
theorem isFinite_dominant_curve : IsFinite f := by
  have : IsProper (f ≫ Y ↘ Spec (.of k)) := by
    rw [(Scheme.Hom.isOver_iff (Spec (.of k))).mp (inferInstance : f.IsOver (Spec (.of k)))]
    infer_instance
  have : IsProper f := IsProper.of_comp f (Y ↘ Spec (.of k))
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdimX : topologicalKrullDim X ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have hdimY : topologicalKrullDim Y ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have hgen : f (genericPoint X) = genericPoint Y := f.genericPoint_eq_of_isDominant
  have hnotClosed : ¬ IsClosed ({genericPoint Y} : Set Y) := by
    intro h
    have hg (y : Y) : y = genericPoint Y := by
      simpa [h.closure_eq] using specializes_iff_mem_closure.mp (genericPoint_specializes y)
    have : Nontrivial Y := Scheme.IsCurveOver.nontrivial k Y
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
    exact hxy ((hg x).trans (hg y).symm)
  have hqf : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦ by
    by_cases hy : y = genericPoint Y
    · subst y
      refine (Set.finite_singleton (genericPoint X)).subset ?_
      intro x hx
      have hfx : f x = genericPoint Y := hx
      by_contra hnx
      apply hnotClosed
      simpa only [Set.image_singleton, hfx] using f.isClosedMap _
        (Scheme.isClosed_singleton_of_ne_genericPoint hdimX (show x ≠ genericPoint X from hnx))
    · exact Scheme.finite_of_isClosed_of_genericPoint_notMem hdimX
        ((Scheme.isClosed_singleton_of_ne_genericPoint hdimY hy).preimage f.continuous)
        (fun h ↦ hy ((Set.mem_singleton_iff.mp h).symm.trans hgen))
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- For a dominant morphism of proper integral curves with smooth target, the scheme-theoretic
fiber degree is constant, including over the geometric points at which Frobenius agrees. -/
theorem finrank_eq_of_dominant_smooth_curve [Smooth (Y ↘ Spec (.of k))] (x y : Y) :
    letI : IsFinite f := isFinite_dominant_curve (k := k) f
    f.finrank x = f.finrank y := by
  let : IsFinite f := isFinite_dominant_curve (k := k) f
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian k Y
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have : Flat f := f.flat_of_isDominant_of_smooth (Y ↘ Spec (.of k))
  exact (f.isLocallyConstant_finrank).apply_eq_of_preconnectedSpace x y

#print axioms isFinite_dominant_curve
#print axioms finrank_eq_of_dominant_smooth_curve

end

section Surface

variable {k : Type u} [Field k] {X C : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] {I J : X.IdealSheafData}
  (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
  (hdim : topologicalKrullDim I.subscheme ≤ 1) (hJ : J.IsEffectiveCartier)
  (hJI : (J.comap I.subschemeι).IsEffectiveCartier)

include hdim hJI in
/-- On a projective surface, the intersection with a properly meeting Cartier fiber is the fiber
degree of the finite flat map from the integral Cartier curve. The given pullback square
identifies the scheme cut out by the two divisors with that fiber. -/
theorem classIntersectionNumber_fiber_eq_finrank
    (f : I.subscheme ⟶ C) [IsFinite f] [Flat f]
    (x : Spec (.of k) ⟶ C) (s : Spec (.of k))
    (hpull : IsPullback (J.comap I.subschemeι).subschemeι
      ((J.comap I.subschemeι).subschemeι ≫ I.subscheme ↘ Spec (.of k)) f x) :
    Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ = (f.finrank (x s) : ℤ) := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdim,
    LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf k I.subschemeι hJ hJI s,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ hpull]

#print axioms classIntersectionNumber_fiber_eq_finrank

end Surface
end GonalityDensity

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {D C : Scheme.{u}} [D.Over (Spec (.of k))]
  [C.Over (Spec (.of k))] [D.IsProjectiveOver k] [C.IsCurveOver k]
  [Smooth (C ↘ Spec (.of k))] [IsIntegral D]
  (g : D ⟶ C) [g.IsOver (Spec (.of k))]

/-- Equal-degree classes on the curve stay equal-degree on both dominant and contracted curves. -/
theorem eulerDegree_pullback_eq_of_curve_eulerDegree_eq
    (hD : topologicalKrullDim D ≤ 1) (A B : LineBundleClass C)
    (hAB : LineBundleClass.eulerDegree k A = LineBundleClass.eulerDegree k B) :
    LineBundleClass.eulerDegree k (LineBundleClass.pullback g A) =
      LineBundleClass.eulerDegree k (LineBundleClass.pullback g B) := by
  have hC := Scheme.IsCurveOver.topologicalKrullDim_eq_one k (X := C)
  by_cases hdom : IsDominant g
  · have : IsProper (g ≫ (C ↘ Spec (.of k))) := by
      rw [comp_over g (Spec (.of k))]
      infer_instance
    have : IsProper g := IsProper.of_comp g (C ↘ Spec (.of k))
    have : Surjective g := inferInstance
    have hdim : topologicalKrullDim D = 1 :=
      le_antisymm hD (hC ▸
        g.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective g.surjective)
    have : D.IsCurveOver k := (Scheme.isCurveOver_iff).mpr
      ⟨inferInstance, inferInstance, hdim⟩
    have : IsFinite g := isFinite_dominant_curve (k := k) g
    have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
    have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr hC.le
    have : Flat g := g.flat_of_isDominant_of_smooth (C ↘ Spec (.of k))
    have hn (y : C) : g.finrank y = g.finrank (genericPoint C) :=
      finrank_eq_of_dominant_smooth_curve (k := k) g y (genericPoint C)
    rw [LineBundleClass.eulerDegree_pullback_of_finrank_eq k g hn,
      LineBundleClass.eulerDegree_pullback_of_finrank_eq k g hn, hAB]
  · let z := g (genericPoint D)
    have hz : z ≠ genericPoint C := fun he ↦ hdom (isDominant_iff_genericPoint_eq.mpr he)
    have hzcl := Scheme.isClosed_singleton_of_ne_genericPoint hC.le hz
    have hf (y : D) : g y = z :=
      Set.mem_singleton_iff.mp (((genericPoint_specializes y).map g.continuous).mem_closed
        hzcl (Set.mem_singleton z))
    let q := g.toSpecResidueField hf
    have hfactor : q ≫ C.fromSpecResidueField z = g := g.toSpecResidueField_fromSpecResidueField hf
    have hpull (L : LineBundleClass C) : LineBundleClass.pullback g L = 1 := by
      rw [← hfactor, ← LineBundleClass.pullback_comp,
        LineBundleClass.eq_one_of_forall_specializes (X := Spec (C.residueField z))
          (IsLocalRing.specializes_closedPoint (R := C.residueField z))
          (LineBundleClass.pullback (C.fromSpecResidueField z) L), LineBundleClass.pullback_one]
    rw [hpull A, hpull B]

#print axioms eulerDegree_pullback_eq_of_curve_eulerDegree_eq

end

end GonalityDensity

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X C : Scheme.{u}} [X.Over (Spec (.of k))]
  [C.Over (Spec (.of k))] [X.IsProjectiveOver k] [C.IsCurveOver k]
  [Smooth (X ↘ Spec (.of k))] [Smooth (C ↘ Spec (.of k))]
  [IsIntegral X] (f : X ⟶ C) [f.IsOver (Spec (.of k))]

/-- Pullbacks of equal-degree classes from a smooth proper curve are numerically
equivalent on a smooth integral projective surface. -/
theorem numericallyEquivalent_pullback_of_curve_eulerDegree_eq
    (hX : topologicalKrullDim X ≤ 2) (A B : LineBundleClass C)
    (hAB : LineBundleClass.eulerDegree k A = LineBundleClass.eulerDegree k B) :
    Chow.NumericallyEquivalent k X (LineBundleClass.pullback f A) (LineBundleClass.pullback f B) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  have (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    IsRegular.uniqueFactorizationMonoid_stalk x
      (WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hX))
  let form := Chow.classIntersectionForm k hX
  let difference := form (Additive.ofMul (LineBundleClass.pullback f A)) -
    form (Additive.ofMul (LineBundleClass.pullback f B))
  rw [Chow.numericallyEquivalent_iff]
  intro L
  suffices hL : difference (Additive.ofMul L) = 0 by
    apply sub_eq_zero.mp
    simpa only [difference, LinearMap.sub_apply, form, Chow.classIntersectionForm_apply,
      toMul_ofMul] using hL
  have hprime (η : CodimensionOnePoint X) :
      difference (Additive.ofMul
        (LineBundleClass.mk
          (isEffectiveCartier_vanishingIdeal_closure_singleton η.property).toInvertibleSheaf)⁻¹) = 0 := by
    let I := vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : TopologicalSpace.Closeds X)
    let hI : I.IsEffectiveCartier :=
      isEffectiveCartier_vanishingIdeal_closure_singleton η.property
    have hdimI : topologicalKrullDim I.subscheme ≤ 1 := by
      rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι,
        range_subschemeι, coe_support_vanishingIdeal]
      refine topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
      · intro x
        exact WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hX)
      · exact Order.coheight_ne_zero.mp (by simp [η.property])
    have : I.subscheme.IsProjectiveOver k :=
      Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
    simp only [difference, LinearMap.sub_apply, form, Chow.classIntersectionForm_apply,
      toMul_ofMul]
    apply sub_eq_zero.mpr
    rw [Chow.classIntersectionNumber_comm (LineBundleClass.pullback f A),
      Chow.classIntersectionNumber_comm (LineBundleClass.pullback f B)]
    change Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.pullback f A) =
      Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.pullback f B)
    rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdimI,
      Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdimI,
      LineBundleClass.intersectionNumber_pullback, LineBundleClass.intersectionNumber_pullback]
    exact eulerDegree_pullback_eq_of_curve_eulerDegree_eq (I.subschemeι ≫ f) hdimI A B hAB
  obtain ⟨E, rfl⟩ := Scheme.CartierDivisor.weilToLineBundleClassHom_surjective
    (X := X) (Additive.ofMul L)
  change difference (Scheme.CartierDivisor.weilToLineBundleClassHom X E) = 0
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp [hD, hE]
  | single η z =>
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single, map_zsmul]
    change z • difference (Additive.ofMul
      (LineBundleClass.mk
        (isEffectiveCartier_vanishingIdeal_closure_singleton η.property).toInvertibleSheaf)⁻¹) = 0
    rw [hprime η, smul_zero]

-- This applies in particular when the surface map is the product of the curve automorphism
-- and Frobenius on the second factor.
/-- A surface endomorphism over a curve automorphism fixes the numerical class of
every line bundle pulled back from the curve. -/
theorem numericallyEquivalent_pullback_curve_class_of_comp
    (hX : topologicalKrullDim X ≤ 2) (u : X ⟶ X) (τ : C ⟶ C) [IsIso τ]
    (hτ : τ ≫ (C ↘ Spec (.of k)) = C ↘ Spec (.of k)) (hu : u ≫ f = f ≫ τ)
    (V : LineBundleClass C) :
    Chow.NumericallyEquivalent k X
      (LineBundleClass.pullback u (LineBundleClass.pullback f V)) (LineBundleClass.pullback f V) := by
  rw [LineBundleClass.pullback_comp, hu, ← LineBundleClass.pullback_comp]
  exact numericallyEquivalent_pullback_of_curve_eulerDegree_eq f hX _ _
    (LineBundleClass.eulerDegree_pullback_of_isIso τ hτ V)

#print axioms numericallyEquivalent_pullback_of_curve_eulerDegree_eq
#print axioms numericallyEquivalent_pullback_curve_class_of_comp

end

end GonalityDensity

end
