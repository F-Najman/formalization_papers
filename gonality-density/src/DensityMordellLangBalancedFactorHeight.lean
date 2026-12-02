import DensityMordellLangBalancedColumnCounts
import DensityMordellLangDeformedSliceBezout

/-! # Bounds independent of the ratios of the transverse degree budgets -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] {r : ℕ}

/-- The factor-height error contributes the sum of input parameter degrees
to each cut column and only one degree to each graph column. -/
theorem deformedSliceFactorHeightBound_expand (N : ℕ) (h : ℝ) (m : ℕ)
    (W : (Fin (r+1) → ℕ) → ℕ) :
    let Q := totalWeight k
    let D : ℝ := Module.finrank ℚ k
    let A := h + Q * (Real.log 3 + Real.log (2*m+1)) +
      D * 2 * Real.log 2 * (∑ j : Fin (r+1), W (Pi.single j 1) : ℕ)
    let B := (Q + D*2) * Real.log 2
    deformedSliceFactorHeightBound k σ N h m W =
      ((Fintype.card σ).multichoose (N+1) : ℝ)*A +
      ((Fintype.card σ + N).choose N : ℝ)*B := by
  classical
  intro Q D A B
  have hs : (∑ j : Fin (r+1), (Pi.single j (1 : ℕ)) 0) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (r+1))]
    · simp
    · intro j _ hj
      exact Pi.single_eq_of_ne hj.symm _
    · simp
  unfold deformedSliceFactorHeightBound deformedSliceInitialHeightBound deformedSliceDegreeBound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one]
  push_cast
  dsimp only [A, B, Q, D]
  push_cast
  ring

/-- After taking a factor on the balanced power cover and cancelling its
multiplicity, the remaining coefficient-height budget is uniform in
the relative sizes of the transverse coordinate degrees. -/
theorem balanced_deformedSlice_factorHeight [DecidableEq σ]
    (v : σ) (w : σ → ℕ) (L N C : ℕ) (hw : ∀ i, 0 < w i) (hL : ∀ i, w i ≤ L)
    (hN : Fintype.card σ + N ≤ C * L)
    (h : ℝ) (hh : 0 ≤ h) (m : ℕ) (W : (Fin (r+1) → ℕ) → ℕ) (H : ℝ)
    (hcover : ((∏ i ∈ univ.erase v, sliceBalancingPower L (w i) : ℕ) : ℝ) * H ≤
      deformedSliceFactorHeightBound k σ N h m W) :
    let n := Fintype.card σ
    let T := ∏ i ∈ univ.erase v, w i
    let Q := totalWeight k
    let D : ℝ := Module.finrank ℚ k
    H ≤ (C : ℝ)^(n-1)*T * (h + Q*(Real.log 3 + Real.log (2*m+1)) +
        D*2*Real.log 2*(∑ j : Fin (r+1), W (Pi.single j 1) : ℕ)) +
      (C : ℝ)^n*L*T*((Q+D*2)*Real.log 2) := by
  intro n T Q D
  have hb := (balanced_projection_estimates v w L N C hw hL hN).2.2
  rw [deformedSliceFactorHeightBound_expand] at hcover
  have hQ : 0 ≤ Q := by exact_mod_cast (Nat.zero_le (totalWeight k))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hl : 0 ≤ Real.log (2*(m : ℝ)+1) := Real.log_nonneg (by linarith [show (0:ℝ) ≤ m by positivity])
  apply hb H _ _ _ _ hcover
  · positivity
  · positivity

end GonalityDensity

#print axioms GonalityDensity.deformedSliceFactorHeightBound_expand
#print axioms GonalityDensity.balanced_deformedSlice_factorHeight
