import DensityWeightedFlagComponents

/-!
# The weighted intersection witness over a finite field

For the sum of surface pairings, each divisor class has a common
degree against the horizontal polarization after division by the
degree of the component polarization. This proportionality allows
the Hodge inequality to descend from the surface components to the
weighted pairing, even when the common slice is disconnected.
-/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

universe u v

noncomputable section

private theorem realPicard_tmul {X : Scheme.{u}} (r : ℝ)
    (L : Additive (LineBundleClass X)) :
    r ⊗ₜ[ℤ] L = r • realPicardClass L.toMul := by
  exact TensorProduct.tmul_eq_smul_one_tmul _ _

private theorem realPicard_linearMap_ext {X : Scheme.{u}} {E : Type v}
    [AddCommMonoid E] [Module ℝ E] {f g : RealPicard X →ₗ[ℝ] E}
    (h : ∀ L, f (realPicardClass L) = g (realPicardClass L)) : f = g := by
  apply LinearMap.ext
  intro P
  induction P using TensorProduct.inductionOn with
  | tmul r L => rw [realPicard_tmul, map_smul, map_smul, h]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]

private theorem realPicard_bilinForm_ext {X : Scheme.{u}}
    {B D : LinearMap.BilinForm ℝ (RealPicard X)}
    (h : ∀ L M, B (realPicardClass L) (realPicardClass M) =
      D (realPicardClass L) (realPicardClass M)) : B = D := by
  have hr (L : LineBundleClass X) : B (realPicardClass L) = D (realPicardClass L) :=
    realPicard_linearMap_ext (h L)
  apply LinearMap.ext
  intro P
  apply LinearMap.ext
  intro Q
  have hl : B.flip Q = D.flip Q :=
    realPicard_linearMap_ext fun L ↦ LinearMap.congr_fun (hr L) Q
  exact LinearMap.congr_fun hl P

section ComponentHodge

variable {ι : Type u} [Fintype ι] {E : Type v} [AddCommGroup E] [Module ℝ E]
  (B : ι → LinearMap.BilinForm ℝ E) (V H : E)

local notation "F" => (∑ i, B i)

/-- The total pairing satisfies Hodge nonpositivity on the common orthogonal
complement. Orthogonality to the horizontal class holds on each component by
proportionality. Removing the remaining vertical pairing on each component
does not change its self-intersection. -/
theorem sum_component_hodge_nonpos
    (hSymm : ∀ i, (B i).IsSymm)
    (hM : ∀ i, 0 < B i V H) (hTotal : 0 < F V H)
    (hHH : ∀ i, B i H H = 0)
    (hHorizontal : ∀ P, ∃ t : ℝ, ∀ i, B i P H = t * B i V H)
    (hIndex : ∀ i P, B i P V = 0 → B i P H = 0 → B i P P ≤ 0)
    (P : E) (hPH : F P H = 0) : F P P ≤ 0 := by
  obtain ⟨t, ht⟩ := hHorizontal P
  have ht₀ : t = 0 := by
    have heq : F P H = t * F V H := by
      simp only [LinearMap.sum_apply, ht, Finset.mul_sum]
    rw [hPH] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right hTotal.ne'
  simp only [LinearMap.sum_apply]
  apply Finset.sum_nonpos
  intro i _
  have hHi : B i P H = 0 := by rw [ht, ht₀, zero_mul]
  let a := B i P V / B i V H
  let Q := P - a • H
  have hQV : B i Q V = 0 := by
    simp only [Q, a, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left,
      (hSymm i).eq H V, div_mul_cancel₀ _ (hM i).ne', sub_self]
  have hQH : B i Q H = 0 := by
    simp [Q, hHi, hHH i]
  have hQQ : B i Q Q = B i P P := by
    simp [Q, LinearMap.BilinForm.sub_right, hHi, (hSymm i).eq H P, hHH i]
  exact hQQ ▸ hIndex i Q hQV hQH

end ComponentHodge

section Witness

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [X.IsProjectiveOver K] {H : LineBundleClass X} {n : ℕ} {ι : Type u} [Fintype ι]
  (T : PolarizedSurfaceComponents K H n ι) (f : X ⟶ X) (V Z : LineBundleClass X)

local notation "W" => (fun L D ↦ weightedEulerIntersectionNumber K H L D n)
local notation "F" => T.pairing
local notation "B" => T.componentPairing
local notation "Vr" => realPicardClass V
local notation "Hr" => realPicardClass H
local notation "Zr" => realPicardClass Z
local notation "fPullback" => realPicardPullback f

omit [Fintype ι] in
/-- A common integer degree on the horizontal projections extends to a common
real coefficient for every real Picard class. -/
theorem exists_horizontal_coefficient_of_componentIntersection
    (hDegree : ∀ L : LineBundleClass X, ∃ b : ℤ, ∀ i,
      T.componentIntersection i L H = b * T.componentIntersection i V H)
    (P : RealPicard X) : ∃ t : ℝ, ∀ i, B i P Hr = t * B i Vr Hr := by
  induction P using TensorProduct.inductionOn with
  | tmul r L =>
    obtain ⟨b, hb⟩ := hDegree L.toMul
    refine ⟨r * (b : ℝ), fun i ↦ ?_⟩
    rw [realPicard_tmul, LinearMap.BilinForm.smul_left, T.componentPairing_class,
      T.componentPairing_class, hb, Int.cast_mul, mul_assoc]
  | add P Q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun i ↦ by rw [LinearMap.BilinForm.add_left, ha, hb, add_mul]⟩

/-- The actual weighted pairing gives the Section 4 witness for Frobenius of degree q. The
Frobenius and agreement estimates are on integer Cartier classes. Hodge on
the surface components and the common horizontal degrees suffice for Hodge
on the weighted pairing. -/
def densityIntersectionAtFiniteField_of_weighted_components {q S d b : ℕ} (hb : b ≤ d)
    (hM : ∀ i, 0 < T.componentIntersection i V H)
    (hTotal : 0 < W V H) (hHeight : 0 < W Z V)
    (hVV : W V V = 0) (hHH : ∀ i, T.componentIntersection i H H = 0)
    (hDegree : ∀ L : LineBundleClass X, ∃ b : ℤ, ∀ i,
      T.componentIntersection i L H = b * T.componentIntersection i V H)
    (hZH : W Z H = (b : ℤ) * W V H) (hSelf : 0 ≤ W Z Z)
    (hIndex : ∀ i P, B i P Vr = 0 → B i P Hr = 0 → B i P P ≤ 0)
    (hV : ∀ L, W L (LineBundleClass.pullback f V) = W L V)
    (hH : LineBundleClass.pullback f H = H ^ q)
    (hScale : ∀ L D, W (LineBundleClass.pullback f L) (LineBundleClass.pullback f D) =
      (q : ℤ) * W L D)
    (hMixed : (S : ℤ) * W Z V ≤ W Z (LineBundleClass.pullback f Z)) :
    DensityIntersectionAtFiniteField q S d (RealPicard X) := by
  have hV' : (F).flip (fPullback Vr) = (F).flip Vr := by
    apply realPicard_linearMap_ext
    intro L
    change F (realPicardClass L) (fPullback Vr) = F (realPicardClass L) Vr
    rw [realPicardPullback_class, T.pairing_class, T.pairing_class]
    exact_mod_cast hV L
  have hScale' : (F).compl₁₂ fPullback fPullback = (q : ℝ) • F := by
    apply realPicard_bilinForm_ext
    intro L D
    change F (fPullback (realPicardClass L)) (fPullback (realPicardClass D)) =
      (q : ℝ) * F (realPicardClass L) (realPicardClass D)
    rw [realPicardPullback_class, realPicardPullback_class, T.pairing_class, T.pairing_class]
    exact_mod_cast hScale L D
  have hPositive : 0 < F Vr Hr := by rw [T.pairing_class]; exact_mod_cast hTotal
  have hI (P : RealPicard X) (_hPV : F P Vr = 0) (hPH : F P Hr = 0) : F P P ≤ 0 :=
    sum_component_hodge_nonpos B Vr Hr T.componentPairing_isSymm
      (fun i ↦ by rw [T.componentPairing_class]; exact_mod_cast hM i)
      hPositive (fun i ↦ by rw [T.componentPairing_class, hHH, Int.cast_zero])
      (exists_horizontal_coefficient_of_componentIntersection T V hDegree) hIndex P hPH
  refine
    { intersection := F
      symmetric := T.pairing_isSymm
      frobeniusPullback := fPullback
      vertical := Vr
      horizontal := Hr
      divisor := Zr
      degree := b
      degree_le := hb
      verticalDegree := F Zr Vr
      polarizationDegree := F Vr Hr
      verticalDegree_pos := by rw [T.pairing_class]; exact_mod_cast hHeight
      polarizationDegree_pos := hPositive
      vertical_square := by rw [T.pairing_class]; exact_mod_cast hVV
      horizontal_square := by
        simp only [T.pairing_apply, T.componentPairing_class, hHH, Int.cast_zero, Finset.sum_const_zero]
      vertical_horizontal := rfl
      divisor_horizontal := by rw [T.pairing_class, T.pairing_class]; exact_mod_cast hZH
      divisor_vertical := rfl
      divisor_square_nonneg := by rw [T.pairing_class]; exact_mod_cast hSelf
      hodge_index := hI
      pullback_vertical := fun a ↦ LinearMap.congr_fun hV' a
      pullback_horizontal := fun a ↦ by
        rw [realPicardPullback_class, hH, realPicardClass_pow, LinearMap.BilinForm.smul_right]
      pullback_pairing := fun a b' ↦ LinearMap.congr_fun (LinearMap.congr_fun hScale' a) b'
      agreement_contribution := by
        rw [realPicardPullback_class, T.pairing_class, T.pairing_class]
        exact_mod_cast hMixed }

/-- The weighted intersection witness specialized to a field of nine elements. -/
def densityIntersectionAtThree_of_weighted_components {S d b : ℕ} (hb : b ≤ d)
    (hM : ∀ i, 0 < T.componentIntersection i V H)
    (hTotal : 0 < W V H) (hHeight : 0 < W Z V)
    (hVV : W V V = 0) (hHH : ∀ i, T.componentIntersection i H H = 0)
    (hDegree : ∀ L : LineBundleClass X, ∃ b : ℤ, ∀ i,
      T.componentIntersection i L H = b * T.componentIntersection i V H)
    (hZH : W Z H = (b : ℤ) * W V H) (hSelf : 0 ≤ W Z Z)
    (hIndex : ∀ i P, B i P Vr = 0 → B i P Hr = 0 → B i P P ≤ 0)
    (hV : ∀ L, W L (LineBundleClass.pullback f V) = W L V)
    (hH : LineBundleClass.pullback f H = H ^ (9 : ℕ))
    (hScale : ∀ L D, W (LineBundleClass.pullback f L) (LineBundleClass.pullback f D) =
      9 * W L D)
    (hMixed : (S : ℤ) * W Z V ≤ W Z (LineBundleClass.pullback f Z)) :
    DensityIntersectionAtThree S d (RealPicard X) := by
  exact (densityIntersectionAtFiniteField_of_weighted_components T f V Z (q := 9)
    hb hM hTotal hHeight hVV hHH hDegree hZH hSelf hIndex hV hH
    (by simpa only [Nat.cast_ofNat] using hScale) hMixed).atThree

end Witness

#print axioms sum_component_hodge_nonpos
#print axioms exists_horizontal_coefficient_of_componentIntersection
#print axioms densityIntersectionAtThree_of_weighted_components

end
end GonalityDensity
