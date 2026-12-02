import DensityMordellLangDyadicDifferenceLaws

/-! # Heights of frame values at dyadic sums -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open Height Finset

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
local notation "T" => Additive ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ J.toOver)

/-- The projective parallelogram inequality with the precise weight
dependence of the error; the height model supplies its comparison constant. -/
theorem projectiveHeight_weighted_parallelogram (D : AbelianProjectiveHeightData J)
    (a b : ℕ) (x y : T) :
    2*((a:ℝ)^2*D.pointHeight x.toMul + (b:ℝ)^2*D.pointHeight y.toMul) ≤
      D.pointHeight (a • x + b • y).toMul + D.pointHeight (a • x - b • y).toMul +
        2*D.comparisonBound*((a:ℝ)^2 + (b:ℝ)^2 + 1) := by
  let Q := D.quadraticHeight
  have hn (t : ℕ) (z : T) : Q (t • z) = (t:ℝ)^2 * Q z := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, Q.map_smul]
    simp [zsmul_eq_mul,pow_two]
  obtain ⟨B,h⟩ := Q.exists_companion
  have h₁ := h (a • x) (b • y)
  have h₂ := h (a • x) (-(b • y))
  rw [← sub_eq_add_neg, Q.map_neg, map_neg] at h₂
  have hpar : Q (a • x + b • y) + Q (a • x - b • y) = 2*((a:ℝ)^2*Q x + (b:ℝ)^2*Q y) := by
    rw [← hn,← hn]
    linarith only [h₁,h₂]
  have hc (z : T) : |Q z - D.pointHeight z.toMul| ≤ D.comparisonBound := D.height_comparison z
  have hx := mul_le_mul_of_nonneg_left (abs_le.mp (hc x)).1 (sq_nonneg (a:ℝ))
  have hy := mul_le_mul_of_nonneg_left (abs_le.mp (hc y)).1 (sq_nonneg (b:ℝ))
  linarith only [hpar,hx,hy,(abs_le.mp (hc (a • x + b • y))).2,(abs_le.mp (hc (a • x - b • y))).2]

/-- At each adjacent dyadic pair choose a law computing its sum.  The
joint product of their evaluated frame coordinates has height equal to
the sum of the point heights, with the fixed Veronese factor. -/
theorem exists_dyadic_sum_frame_height (D : AbelianProjectiveHeightData J) :
    letI := D.finiteIndex
    ∃ m d : ℕ, 0 < d ∧
      ∃ (Q : ℕ → ℕ → D.index × D.index × D.index → (Fin d → D.index) →
          MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) (B : ℝ), 0 ≤ B ∧
        (∀ r s b t, (Q r s b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) ((2*d)*4^r) ∧ (Q r s b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ((2*d)*4^s)) ∧
        (∀ (r s : ℕ) {I : Type u} [Finite I] (b : I → D.index × D.index × D.index)
          (t : I → (Fin d → D.index)) (a : I → ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) →₀ ℕ),
          Height.logHeightAff (fun j ↦ (Q r s (b j) (t j)).coeff (a j)) ≤ B*((4:ℝ)^r+4^s)) ∧
        ∀ (n : ℕ) (r : Fin (n+1) → ℕ) (x : Fin (n+1) → T),
          ∃ b : Fin n → D.index × D.index × D.index,
          let v (i : Fin (n+1)) := projectivePowerCoordinates (m+1) (D.coordinates (x i))
          logHeight (fun t : Fin n → (Fin d → D.index) ↦ ∏ i,
            MvPolynomial.aeval (Sum.elim (v i.castSucc) (v i.succ)) (Q (r i.castSucc) (r i.succ) (b i) (t i))) =
            d * ∑ i : Fin n, D.pointHeight (((2^(r i.castSucc):ℕ) • x i.castSucc +
              (2^(r i.succ):ℕ) • x i.succ).toMul) := by
  classical
  let := D.finiteIndex
  obtain ⟨m,d,hd,Q,B,hB,hQ,he,hh⟩ := exists_heightModel_dyadicSumOrDifferenceLaws D
  refine ⟨m,d,hd,(fun r s ↦ Q r s true),B,hB,fun r s ↦ hQ r s true,
    (fun r s _ _ ↦ hh r s (fun _ ↦ true)),?_⟩
  intro n r x
  let z (i : Fin n) := (2^(r i.castSucc):ℕ) • x i.castSucc + (2^(r i.succ):ℕ) • x i.succ
  choose b c hc h using fun i : Fin n ↦ he (r i.castSucc) (r i.succ) true (x i.castSucc) (x i.succ)
  let v (i : Fin (n+1)) := projectivePowerCoordinates (m+1) (D.coordinates (x i))
  let frame (i : Fin n) (t : Fin d → D.index) :=
    MvPolynomial.aeval (Sum.elim (v i.castSucc) (v i.succ)) (Q (r i.castSucc) (r i.succ) true (b i) t)
  have hf (i) : frame i = c i • projectivePowerCoordinates d (D.coordinates (z i)) := h i
  have hn (i) : frame i ≠ 0 := by
    rw [hf]
    apply smul_ne_zero (hc i)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (D.coordinates_nonzero (z i))
    exact Function.ne_iff.mpr ⟨fun _ ↦ j, by simpa [projectivePowerCoordinates] using pow_ne_zero d hj⟩
  refine ⟨b,?_⟩
  change logHeight (fun t : Fin n → (Fin d → D.index) ↦ ∏ i, frame i (t i)) = _
  rw [logHeight_fun_prod_eq hn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf, Height.logHeight_smul_eq_logHeight _ (hc i),
    logHeight_projectivePowerCoordinates d (D.coordinates_nonzero (z i))]
  rfl

end GonalityDensity

#print axioms GonalityDensity.projectiveHeight_weighted_parallelogram
#print axioms GonalityDensity.exists_dyadic_sum_frame_height
