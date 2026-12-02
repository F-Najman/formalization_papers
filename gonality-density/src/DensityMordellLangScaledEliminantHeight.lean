import DensityMordellLangScaledMultiplicationDeterminant
import DensityMordellLangDeterminantHeight
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

private theorem coeff_rename_succ_from_source {k : Type*} [CommRing k] {n : ℕ}
    (δ : MvPolynomial (Fin n) k) (s : Fin (n+1) →₀ ℕ) :
    (rename Fin.succ δ).coeff s = 0 ∨ ∃ t, (rename Fin.succ δ).coeff s = δ.coeff t := by
  by_cases h : (rename Fin.succ δ).coeff s = 0
  · exact Or.inl h
  · obtain ⟨t,rfl,_⟩ := coeff_rename_ne_zero Fin.succ δ s h
    exact Or.inr ⟨t,coeff_rename_mapDomain _ (Fin.succ_injective n) _ _⟩

/-- Height of the actual scaled characteristic polynomial from a joint
coefficient witness for the denominator and multiplication matrices. -/
theorem logHeight_scaled_multiplication_eliminant_le
    {k I U : Type*} [Field k] [NumberField k] [Fintype I] [DecidableEq I] [Finite U] {n : ℕ}
    (δ : MvPolynomial (Fin n) k) (M : Matrix I I (MvPolynomial (Fin n) k))
    (v : U → k) (hδ : ∀ a, δ.coeff a = 0 ∨ ∃ u, δ.coeff a = v u)
    (hM : ∀ i j a, (M i j).coeff a = 0 ∨ ∃ u, (M i j).coeff a = v u)
    (S : ℕ) (hS : 1 ≤ S)
    (hSupp : ∀ i j, (((diagonal (fun _ : I ↦ rename Fin.succ δ * X 0) -
        M.map (rename Fin.succ)) : Matrix I I (MvPolynomial (Fin (n+1)) k)) i j).support.card ≤ S) :
    let P := (finSuccEquiv k n).symm (M.charpoly.comp (Polynomial.C δ * Polynomial.X))
    P.logHeight ≤ Fintype.card I * Height.logHeightAff v + totalWeight k *
      (Real.log (Fintype.card I)! + Fintype.card I * (Real.log S + Real.log 2)) := by
  intro P
  unfold P
  rw [scaled_multiplication_eliminant_eq_det]
  let Z := diagonal (fun _ : I ↦ rename Fin.succ δ * X 0) - M.map (rename Fin.succ)
  let y : Option U → k := fun i ↦ i.elim 1 v
  have sup_y (w : AbsoluteValue k ℝ) : (⨆ i, w (y i)) = max (⨆ i, w (v i)) 1 := by
    refine le_antisymm ?_ ?_
    · apply Real.iSup_le _ (by positivity)
      intro i
      cases i with
      | none => exact (map_one w).le.trans (le_max_right _ _)
      | some x => exact (Finite.le_ciSup (fun u ↦ w (v u)) x).trans (le_max_left _ _)
    · apply max_le
      · apply Real.iSup_le _ (Real.iSup_nonneg fun _ ↦ w.nonneg _)
        intro i
        exact Finite.le_ciSup (fun u ↦ w (y u)) (some i)
      · exact (map_one w).ge.trans (Finite.le_ciSup (fun u ↦ w (y u)) none)
  have hy : Height.logHeight y = Height.logHeightAff v := rfl
  have hsource (f : MvPolynomial (Fin n) k)
      (hf : ∀ a, f.coeff a = 0 ∨ ∃ u, f.coeff a = v u)
      (w : AbsoluteValue k ℝ) (s : Fin (n+1) →₀ ℕ) :
      w ((rename Fin.succ f).coeff s) ≤ ⨆ i, w (y i) := by
    rcases coeff_rename_succ_from_source f s with h | ⟨a,ha⟩
    · rw [h,map_zero]
      exact Real.iSup_nonneg fun _ ↦ w.nonneg _
    · rw [ha,sup_y]
      exact (coefficient_le_tupleSup w v (hf a)).trans (le_max_left _ _)
  have hdiag (w : AbsoluteValue k ℝ) (i j : I) (s : Fin (n+1) →₀ ℕ) :
      w ((diagonal (fun _ : I ↦ rename Fin.succ δ * X 0) i j).coeff s) ≤ ⨆ i, w (y i) := by
    rw [diagonal_apply]
    split_ifs
    · rw [coeff_mul_X']
      split_ifs
      · exact hsource δ hδ w _
      · simp; exact Real.iSup_nonneg fun _ ↦ w.nonneg _
    · simp; exact Real.iSup_nonneg fun _ ↦ w.nonneg _
  have hZ := logHeight_det_le_of_localCoefficientBounds Z y hS hSupp
    (C := 2) (by norm_num) (fun w hw i j s ↦ ?_) (fun w hw i j s ↦ ?_)
  · simpa only [hy] using hZ
  · simp only [Z, Matrix.sub_apply, Matrix.map_apply, MvPolynomial.coeff_sub]
    rw [sub_eq_add_neg]
    apply (w.add_le _ _).trans
    rw [w.map_neg]
    linarith [hdiag w i j s, hsource (M i j) (hM i j) w s]
  · simp only [Z, Matrix.sub_apply, Matrix.map_apply, MvPolynomial.coeff_sub]
    rw [sub_eq_add_neg]
    apply (isNonarchimedean w hw _ _).trans
    rw [w.map_neg]
    exact max_le (hdiag w i j s) (hsource (M i j) (hM i j) w s)

end GonalityDensity

#print axioms GonalityDensity.logHeight_scaled_multiplication_eliminant_le
