import DensityMordellLangConcreteSmallFrameGap

/-! # Lower height of the actual pure sum frame -/

open Finset Height AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
local notation "T" => Additive ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ J.toOver)

/-- The pure frame has the lower bound required by the chart alternative.
Each factor's contribution to the comparison error is charged to its own
cut budget. -/
theorem projectiveHeight_pure_sum_frame_lower (D : AbelianProjectiveHeightData J)
    {n : ℕ} (a : Fin (n+1) → ℕ) (ha : ∀ i, 0 < a i)
    (x : Fin (n+1) → T) (s : ℕ) (c : k) (hc : c ≠ 0)
    (cost : Fin (n+1) → ℝ) (hcost : ∀ i, 1 ≤ cost i) :
    letI := D.finiteIndex
    let h (i : Fin (n+1)) := D.pointHeight (x i).toMul
    let plus (i : Fin n) := a i.castSucc • x i.castSucc + a i.succ • x i.succ
    let minus (i : Fin n) := a i.castSucc • x i.castSucc - a i.succ • x i.succ
    let H := ∑ i, (a i : ℝ)^2*cost i
    let W := ∑ i : Fin n, ((a i.castSucc : ℝ)^2*h i.castSucc + (a i.succ : ℝ)^2*h i.succ)
    (s : ℝ)*(2*W - (∑ i, D.pointHeight (minus i).toMul) - (6*D.comparisonBound)*H) ≤
      Height.logHeight (fun j : Fin n → D.index => c * ∏ i, (D.coordinates (plus i) (j i))^s) := by
  intro h plus minus H W
  rw [projectiveHeight_pure_sum_frame D a x s c hc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let S := ∑ i, (a i : ℝ)^2
  have hSH : S ≤ H := Finset.sum_le_sum fun i _ => by
    simpa only [_root_.mul_one] using mul_le_mul_of_nonneg_left (hcost i) (sq_nonneg (a i : ℝ))
  have hEdge := adjacentWeightedSum_le_twice (fun i => (a i : ℝ)^2) (fun _ => sq_nonneg _)
  have hOne : (n : ℝ) ≤ S := by
    have hh : (∑ _i : Fin (n+1), (1:ℝ)) ≤ S := Finset.sum_le_sum fun i _ =>
      one_le_pow₀ (by exact_mod_cast ha i)
    simp at hh
    linarith
  have hErr : (∑ i : Fin n, ((a i.castSucc : ℝ)^2+(a i.succ : ℝ)^2+1)) ≤ 3*H := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,_root_.mul_one]
    dsimp only [S] at hEdge hOne hSH
    linarith
  have hErrMul := mul_le_mul_of_nonneg_left hErr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) D.comparisonBound_nonnegative)
  have hP := projectiveHeight_adjacent_sum_lower D a x
  dsimp only [W, h, minus, plus]
  linarith only [hErrMul,hP]

/-- The projective comparison is unchanged by the indexing of the actual
chart frame or by a common nonzero trivialization scalar. -/
theorem projectiveHeight_pure_sum_frame_lower_of_coordinates
    (D : AbelianProjectiveHeightData J) {n : ℕ} {I : Type*} [Finite I]
    (a : Fin (n+1) → ℕ) (ha : ∀ i, 0 < a i)
    (x : Fin (n+1) → T) (s : ℕ) (c : k) (hc : c ≠ 0)
    (cost : Fin (n+1) → ℝ) (hcost : ∀ i, 1 ≤ cost i)
    (e : I ≃ (Fin n → D.index)) (f : I → k)
    (hf : ∀ j, f j = c * ∏ i,
      (D.coordinates (a i.castSucc • x i.castSucc + a i.succ • x i.succ) (e j i))^s) :
    (s : ℝ)*(2*(∑ i : Fin n,
      ((a i.castSucc : ℝ)^2*D.pointHeight (x i.castSucc).toMul +
        (a i.succ : ℝ)^2*D.pointHeight (x i.succ).toMul)) -
      (∑ i : Fin n, D.pointHeight (a i.castSucc • x i.castSucc - a i.succ • x i.succ).toMul) -
      (6*D.comparisonBound)*∑ i, (a i : ℝ)^2*cost i) ≤ Height.logHeight f := by
  letI := D.finiteIndex
  let g (j : Fin n → D.index) :=
    c * ∏ i, (D.coordinates (a i.castSucc • x i.castSucc + a i.succ • x i.succ) (j i))^s
  have he : f = g ∘ e := funext hf
  rw [he, Height.logHeight_comp_equiv]
  exact projectiveHeight_pure_sum_frame_lower D a ha x s c hc cost hcost

/-- The selected polynomial laws supply the frame lower bound after
specialization to the prescribed point. -/
theorem projectiveHeight_specialized_dyadic_frame_lower
    (D : AbelianProjectiveHeightData J) {n : ℕ} {I R : Type*} [Finite I] [CommRing R]
    (a : Fin (n+1) → ℕ) (ha : ∀ i, 0 < a i)
    (x : Fin (n+1) → T) (d p : ℕ) (cost : Fin (n+1) → ℝ)
    (hcost : ∀ i, 1 ≤ cost i) (φ : R →+* k)
    (e : I ≃ (Fin n → D.index)) (Q : Fin n → D.index → R)
    (b : Fin n → k) (hb : ∀ i, b i ≠ 0)
    (hQ : ∀ i j, φ (Q i j) = b i *
      (D.coordinates (a i.castSucc • x i.castSucc + a i.succ • x i.succ) j)^d)
    (g : I → R) (hg : ∀ j, g j = ∏ i, (Q i (e j i))^p) :
    ((d*p : ℕ) : ℝ)*(2*(∑ i : Fin n,
      ((a i.castSucc : ℝ)^2*D.pointHeight (x i.castSucc).toMul +
        (a i.succ : ℝ)^2*D.pointHeight (x i.succ).toMul)) -
      (∑ i : Fin n, D.pointHeight (a i.castSucc • x i.castSucc - a i.succ • x i.succ).toMul) -
      (6*D.comparisonBound)*∑ i, (a i : ℝ)^2*cost i) ≤ Height.logHeight (fun j => φ (g j)) := by
  let c := ∏ i, (b i)^p
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero p (hb i)
  apply projectiveHeight_pure_sum_frame_lower_of_coordinates D a ha x (d*p) c hc cost hcost e
  intro j
  rw [hg, map_prod]
  simp only [map_pow,hQ,mul_pow,← pow_mul, Finset.prod_mul_distrib,c]

#print axioms projectiveHeight_pure_sum_frame_lower
#print axioms projectiveHeight_pure_sum_frame_lower_of_coordinates
#print axioms projectiveHeight_specialized_dyadic_frame_lower

end GonalityDensity
