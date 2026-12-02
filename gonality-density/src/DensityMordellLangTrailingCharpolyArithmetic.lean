import DensityMordellLangMixedDeterminantCoefficientHeight
import DensityMordellLangScaledEliminantDegree
import DensityMordellLangScaledEliminantHeight
import DensityMordellLangTraceCoefficientInputs

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues
open scoped Nat

/-- Coordinate degrees of the first nonzero characteristic coefficient
are bounded by the size of the lift times its coordinate entry degrees. -/
theorem degreeOf_trailingCharpoly_le
    {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {r : ℕ}
    (T : Matrix I I (MvPolynomial (Fin r) k)) (D : Fin r → ℕ)
    (hT : ∀ i j l, (T i j).degreeOf l ≤ D l) (l : Fin r) :
    (T.charpoly.trailingCoeff).degreeOf l ≤ Fintype.card I * D l := by
  let P := (finSuccEquiv k r).symm T.charpoly
  have hp : finSuccEquiv k r P = T.charpoly := (finSuccEquiv k r).apply_symm_apply _
  have hn := scaled_multiplication_eliminant_degreeOf_le 1 T D
    (by intro i; simp) (fun l i j ↦ hT i j l)
  have he : T.charpoly.comp (Polynomial.C 1 * Polynomial.X) = T.charpoly := by simp
  have hd : P.degreeOf l.succ ≤ Fintype.card I * D l := by simpa [he] using hn.2 l
  have hh := (degreeOf_coeff_finSuccEquiv_le P T.charpoly.natTrailingDegree l).trans hd
  rw [hp] at hh
  exact hh

/-- Projective coefficient height of the actual first nonzero coefficient
of a scaled multiplication pencil, retaining each block's separate cost. -/
theorem logHeight_trailingCharpoly_le_of_mixed_local_bound
    {k I κ : Type*} [Field k] [NumberField k] [Fintype I] [DecidableEq I] {r : ℕ}
    [Fintype κ] {J : κ → Type*} [∀ i, Finite (J i)]
    (T : Matrix I I (MvPolynomial (Fin r) k)) (x : ∀ i, J i → k)
    (e : κ → ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (S : ℕ)
    (hSupp : ∀ i j, (T i j).support.card ≤ S)
    (hA : ∀ v ∈ archAbsVal (K := k), ∀ i j a,
      v ((T i j).coeff a) ≤ Q * ∏ l, max (⨆ u, v (x l u)) 1 ^ e l)
    (hN : ∀ v : nonarchAbsVal (K := k), ∀ i j a,
      v.val ((T i j).coeff a) ≤ ∏ l, max (⨆ u, v.val (x l u)) 1 ^ e l) :
    T.charpoly.trailingCoeff.logHeight ≤
      totalWeight k * (Real.log (Fintype.card I)! +
        Fintype.card I * (Real.log ↑(S+1) + Real.log (2*Q))) +
        Fintype.card I * ∑ l, e l * Height.logHeightAff (x l) := by
  classical
  let P := (finSuccEquiv k r).symm T.charpoly
  let A : Matrix I I (MvPolynomial (Fin (r+1)) k) :=
    diagonal (fun _ : I ↦ X 0) - T.map (rename Fin.succ)
  have hp : P = A.det := by
    simpa [P,A] using scaled_multiplication_eliminant_eq_det (1 : MvPolynomial (Fin r) k) T
  have hAS (i j : I) : (A i j).support.card ≤ S+1 := by
    have hz : ((diagonal (fun _ : I ↦ X 0) : Matrix I I (MvPolynomial (Fin (r+1)) k)) i j).support.card ≤ 1 := by
      by_cases h : i = j <;> simp [h,Matrix.diagonal_apply,MvPolynomial.support_X]
    have hm : (rename Fin.succ (T i j)).support.card ≤ S :=
      (by rw [support_rename_of_injective (Fin.succ_injective r)]
          exact Finset.card_image_le : _ ≤ (T i j).support.card).trans (hSupp i j)
    let D : Matrix I I (MvPolynomial (Fin (r+1)) k) := diagonal (fun _ : I ↦ X 0)
    change (D i j - rename Fin.succ (T i j)).support.card ≤ _
    exact (card_le_card (support_sub _ _ _)).trans ((card_union_le _ _).trans
      ((Nat.add_le_add hz hm).trans_eq (Nat.add_comm 1 S)))
  let L (w : AbsoluteValue k ℝ) := ∏ l, max (⨆ u, w (x l u)) 1 ^ e l
  have hL (w : AbsoluteValue k ℝ) : 1 ≤ L w :=
    one_le_prod₀ (fun i _ ↦ one_le_pow₀ (le_max_right _ _))
  have hD (w : AbsoluteValue k ℝ) (i j : I) (a : Fin (r+1) →₀ ℕ) :
      w (((diagonal (fun _ : I ↦ X 0) : Matrix I I (MvPolynomial (Fin (r+1)) k)) i j).coeff a) ≤ 1 := by
    by_cases h : i = j <;> simp only [Matrix.diagonal_apply,h,ite_true,ite_false]
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  have hRename (p : MvPolynomial (Fin r) k) (s : Fin (r+1) →₀ ℕ) :
      (rename Fin.succ p).coeff s = 0 ∨ ∃ t, (rename Fin.succ p).coeff s = p.coeff t := by
    by_cases h : (rename Fin.succ p).coeff s = 0
    · exact Or.inl h
    · obtain ⟨t,rfl,_⟩ := coeff_rename_ne_zero Fin.succ p s h
      exact Or.inr ⟨t,coeff_rename_mapDomain _ (Fin.succ_injective r) _ _⟩
  let q := T.charpoly.trailingCoeff
  let a (j : q.support) := j.val.cons T.charpoly.natTrailingDegree
  have hcoeff (j : q.support) : A.det.coeff (a j) = q.coeff j.val := by
    rw [← hp, ← finSuccEquiv_coeff_coeff, show finSuccEquiv k r P = T.charpoly from (finSuccEquiv k r).apply_symm_apply _]
    rfl
  calc
    _ ≤ Height.logHeightAff (fun j : q.support ↦ q.coeff j.val) := by
      rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_support, ← Height.logHeight_eq_log_mulHeight]
      exact Height.logHeight_le_logHeightAff _
    _ = Height.logHeightAff (fun j ↦ A.det.coeff (a j)) := by simp_rw [hcoeff]
    _ ≤ _ := by
      apply logHeightAff_det_coefficients_le_of_mixed_local_bound A x e (2*Q) (by linarith) (S+1) (by omega) hAS _ _ a
      · intro w hw i j s
        change w ((_ - _ : MvPolynomial (Fin (r+1)) k).coeff s) ≤ _
        rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
        apply (w.add_le _ _).trans
        rw [w.map_neg]
        have h₀ := hD w i j s
        have h₁ : w ((rename Fin.succ (T i j)).coeff s) ≤ Q * L w := by
          rcases hRename (T i j) s with h | ⟨t,ht⟩
          · rw [h,map_zero]
            exact mul_nonneg (zero_le_one.trans hQ) (zero_le_one.trans (hL w))
          · rw [ht]
            exact hA w hw i j t
        have h₂ : 1 ≤ Q * L w := one_le_mul_of_one_le_of_one_le hQ (hL w)
        change w (((diagonal (fun _ : I ↦ X 0) : Matrix I I (MvPolynomial (Fin (r+1)) k)) i j).coeff s) +
          w ((rename Fin.succ (T i j)).coeff s) ≤ 2*Q*L w
        linarith
      · intro w i j s
        change w.val ((_ - _ : MvPolynomial (Fin (r+1)) k).coeff s) ≤ L w.val
        rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
        apply (isNonarchimedean w.val w.property _ _).trans
        rw [w.val.map_neg]
        apply max_le ((hD w.val i j s).trans (hL w.val))
        change w.val ((rename Fin.succ (T i j)).coeff s) ≤ L w.val
        rcases hRename (T i j) s with h | ⟨t,ht⟩
        · rw [h,map_zero]
          exact zero_le_one.trans (hL w.val)
        · rw [ht]
          exact hN w i j t

end GonalityDensity

#print axioms GonalityDensity.degreeOf_trailingCharpoly_le
#print axioms GonalityDensity.logHeight_trailingCharpoly_le_of_mixed_local_bound
