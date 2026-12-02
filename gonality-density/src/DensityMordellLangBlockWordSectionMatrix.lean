import DensityMordellLangTraceWordHeight
import DensityMordellLangTraceWordDegree
import DensityMordellLangMixedDeterminantCoefficientHeight

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues TauCeti

variable {k τ κ J : Type*} [Field k] [NumberField k] [Fintype κ] [Fintype J]
  {I σ : κ → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- The matrix of a section given as a combination of tensor-product
words in polynomial multiplication matrices on the separate factors. -/
noncomputable def blockWordSectionMatrix
    (M : ∀ i, σ i → Matrix (I i) (I i) (MvPolynomial τ k))
    (w : ∀ i, J → List (σ i)) (c : J → k) :
    Matrix ((i : κ) → I i) ((i : κ) → I i) (MvPolynomial τ k) :=
  fun a b ↦ ∑ j, C (c j) * ∏ i, (((w i j).map (M i)).prod) (a i) (b i)

/-- The coordinate degree is controlled by the blocks whose matrices
contain the coordinate in question. -/
theorem degreeOf_blockWordSectionMatrix_le
    (M : ∀ i, σ i → Matrix (I i) (I i) (MvPolynomial τ k))
    (w : ∀ i, J → List (σ i)) (c : J → k) (t : τ)
    (d E : κ → ℕ) (hw : ∀ i j, (w i j).length ≤ d i)
    (hM : ∀ i l a b, (M i l a b).degreeOf t ≤ E i)
    (a b : (i : κ) → I i) :
    (blockWordSectionMatrix M w c a b).degreeOf t ≤ ∑ i, d i * E i := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j _
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (degreeOf_matrix_word_le (M i) t (E i) (hM i) _ _ _).trans
    (Nat.mul_le_mul_right _ (hw i j))

/-- The local coefficients of the section matrix involve distinct affine
height factors for the words on the separate projection blocks. -/
theorem local_coeff_blockWordSectionMatrix_le
    (M : ∀ i, σ i → Matrix (I i) (I i) (MvPolynomial τ k))
    (w : ∀ i, J → List (σ i)) (c : J → k)
    {U : κ → Type*} [∀ i, Finite (U i)] (x : ∀ i, U i → k)
    (hM : ∀ i l a b p, (M i l a b).coeff p = 0 ∨ ∃ u, (M i l a b).coeff p = x i u)
    (d S W : κ → ℕ) (hw : ∀ i j, (w i j).length ≤ d i)
    (hS : ∀ i l a b, (M i l a b).support.card ≤ S i) (hW : ∀ i, 1 ≤ W i)
    (hWS : ∀ i j a b, (((w i j).map (M i)).prod a b).support.card ≤ W i) :
    let Q : ℝ := max 1 (Fintype.card J : ℕ) *
      ∏ i, (W i : ℝ) * (max 1 (Fintype.card (I i) * S i : ℕ) : ℝ) ^ d i
    1 ≤ Q ∧
    (∀ v : AbsoluteValue k ℝ, ∀ a b p, v ((blockWordSectionMatrix M w c a b).coeff p) ≤
      Q * (max (⨆ j, v (c j)) 1 * ∏ i, max (⨆ u, v (x i u)) 1 ^ d i)) ∧
    (∀ v : nonarchAbsVal (K := k), ∀ a b p, v.val ((blockWordSectionMatrix M w c a b).coeff p) ≤
      max (⨆ j, v.val (c j)) 1 * ∏ i, max (⨆ u, v.val (x i u)) 1 ^ d i) := by
  classical
  intro Q
  let L (w : AbsoluteValue k ℝ) (i : κ) := max (⨆ u, w (x i u)) 1
  let P (v : AbsoluteValue k ℝ) := max (⨆ j, v (c j)) 1
  let B (i : κ) : ℝ := max 1 (Fintype.card (I i) * S i : ℕ)
  have hB (i : κ) : 1 ≤ B i := by dsimp [B]; exact_mod_cast le_max_left 1 (Fintype.card (I i)*S i)
  have hL (v : AbsoluteValue k ℝ) (i : κ) : 1 ≤ L v i := le_max_right _ _
  have hP (v : AbsoluteValue k ℝ) : 1 ≤ P v := le_max_right _ _
  have hh (v : AbsoluteValue k ℝ) (i : κ) (l a b p) :
      v ((M i l a b).coeff p) ≤ L v i :=
    (coefficient_le_tupleSup v (x i) (hM i l a b p)).trans (le_max_left _ _)
  have ha (v : AbsoluteValue k ℝ) (i : κ) (j : J) (a b : I i) (p : τ →₀ ℕ) :
      v ((((w i j).map (M i)).prod a b).coeff p) ≤ (B i*L v i)^d i := by
    refine (arch_matrix_word_coeff_bound v (M i) (S i) (L v i) (hL v i)
      (hS i) (hh v i) _ _ _ _).trans ?_
    have leB : (Fintype.card (I i):ℝ)*S i ≤ B i := by
      dsimp [B]; exact_mod_cast le_max_right 1 (Fintype.card (I i)*S i)
    apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right leB
      (zero_le_one.trans (hL v i))) _).trans
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (hB i) (hL v i)) (hw i j)
  have hPcoeff (v : AbsoluteValue k ℝ) (j : J) : v (c j) ≤ P v :=
    (coefficient_le_tupleSup v c (Or.inr ⟨j,rfl⟩)).trans (le_max_left _ _)
  have hQ : 1 ≤ Q := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast (le_max_left 1 (Fintype.card J))
    · apply one_le_prod₀
      intro i _
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hW i) (one_le_pow₀ (hB i))
  refine ⟨hQ,?_,?_⟩
  · intro v a b p
    rw [blockWordSectionMatrix,MvPolynomial.coeff_sum]
    apply (v.sum_le _ _).trans
    have hcJ : (Fintype.card J : ℝ) ≤ max 1 (Fintype.card J : ℕ) := by
      exact_mod_cast le_max_right 1 (Fintype.card J)
    calc
      _ ≤ ∑ j : J, P v * ∏ i, (W i : ℝ) * (B i * L v i)^d i := by
        apply Finset.sum_le_sum
        intro j _
        rw [coeff_C_mul,map_mul]
        apply mul_le_mul (hPcoeff v j) ?_ (v.nonneg _) (zero_le_one.trans (hP v))
        refine (MvPolynomial.abv_coeff_prod_le _ (fun i _ ↦ ha v i j (a i) (b i)) p).trans ?_
        apply Finset.prod_le_prod₀
        · intro i _; positivity
        · intro i _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hWS i j (a i) (b i)) (by positivity)
      _ = (Fintype.card J : ℝ) * (P v * ∏ i, (W i : ℝ) * (B i * L v i)^d i) := by simp
      _ ≤ (↑(max 1 (Fintype.card J)) : ℝ) * (P v * ∏ i, (W i : ℝ) * (B i * L v i)^d i) := by
        apply mul_le_mul_of_nonneg_right hcJ
        exact mul_nonneg (zero_le_one.trans (hP v)) (prod_nonneg fun i _ ↦ by
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
            (mul_nonneg (zero_le_one.trans (hB i)) (zero_le_one.trans (hL v i))) _))
      _ = _ := by
        change _ = Q * (P v * ∏ i, L v i ^ d i)
        dsimp only [Q,B]
        simp only [mul_pow,Finset.prod_mul_distrib]
        ring
  · intro v a b p
    rw [blockWordSectionMatrix,MvPolynomial.coeff_sum]
    have hna := isNonarchimedean _ v.property
    have hpos : 0 ≤ P v.val * ∏ i, L v.val i ^ d i :=
      mul_nonneg (zero_le_one.trans (hP v.val))
        (prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (hL v.val i)) _)
    apply abv_nonarchimedean_sum_le_const v.val hna _ _ hpos
    intro j _
    rw [coeff_C_mul,map_mul]
    apply mul_le_mul (hPcoeff v.val j) ?_ (v.val.nonneg _) (zero_le_one.trans (hP v.val))
    apply MvPolynomial.abv_coeff_prod_le_of_isNonarchimedean _ hna _ p
    intro i _ a'
    exact (nonarch_matrix_word_coeff_bound v.val hna (M i) (L v.val i) (hL v.val i)
      (hh v.val i) _ _ _ _).trans (pow_le_pow_right₀ (hL v.val i) (hw i j))

end GonalityDensity

#print axioms GonalityDensity.degreeOf_blockWordSectionMatrix_le
#print axioms GonalityDensity.local_coeff_blockWordSectionMatrix_le
