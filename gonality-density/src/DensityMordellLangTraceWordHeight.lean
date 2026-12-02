import DensityMordellLangNormalFormRowHeight

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues TauCeti

/-- The joint height bound for coefficient rows of polynomial matrix words
also applies to their traces. Summing the diagonal costs only an archimedean
term depending on the common size of the matrices. -/
theorem logHeightAff_trace_word_coefficients_le
    {k σ ι n : Type*} [Field k] [NumberField k] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n (MvPolynomial σ k))
    {I : Type*} [Finite I] (x : I → k)
    (hx : ∀ l i j a, (M l i j).coeff a = 0 ∨ ∃ u, (M l i j).coeff a = x u)
    (S : ℕ) (hS : ∀ l i j, (M l i j).support.card ≤ S)
    {J : Type*} [Finite J] (w : J → List ι) (a : J → (σ →₀ ℕ))
    (D : ℕ) (hD : ∀ l, (w l).length ≤ D) :
    Height.logHeightAff (fun l ↦ (((w l).map M).prod.trace).coeff (a l)) ≤
      totalWeight k * (Real.log (max 1 (Fintype.card n : ℕ)) +
        D * Real.log (max 1 (Fintype.card n * S : ℕ))) + D * Height.logHeightAff x := by
  classical
  let C : ℝ := max 1 (Fintype.card n * S : ℕ)
  let N : ℝ := max 1 (Fintype.card n : ℕ)
  have hC : 1 ≤ C := by dsimp [C]; exact_mod_cast (le_max_left 1 (Fintype.card n * S))
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast (le_max_left 1 (Fintype.card n))
  let X (v : AbsoluteValue k ℝ) := max (⨆ u, v (x u)) 1
  have hX (v : AbsoluteValue k ℝ) : 1 ≤ X v := le_max_right _ _
  have hx' (v : AbsoluteValue k ℝ) (l i j a) : v ((M l i j).coeff a) ≤ X v :=
    (coefficient_le_tupleSup v x (hx l i j a)).trans (le_max_left _ _)
  apply (logHeightAff_le_of_local_affineFactor_pow x _ (N*C^D)
    (one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hC)) D ?_ ?_).trans_eq
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  · intro v _ l
    rw [Matrix.trace, MvPolynomial.coeff_sum]
    apply (v.sum_le _ _).trans
    have hc : (Fintype.card n : ℝ)*S ≤ C := by dsimp [C]; exact_mod_cast le_max_right 1 (Fintype.card n*S)
    have hcard : (Fintype.card n : ℝ) ≤ N := by dsimp [N]; exact_mod_cast le_max_right 1 (Fintype.card n)
    calc
      _ ≤ ∑ _i : n, (C * X v)^D := by
        apply Finset.sum_le_sum
        intro i _
        apply (arch_matrix_word_coeff_bound v M S (X v) (hX v) hS (hx' v) _ _ _ _).trans
        apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc (by positivity)) _).trans
        exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC (hX v)) (hD l)
      _ = Fintype.card n * ((C * X v)^D) := by simp
      _ ≤ N * ((C * X v)^D) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [mul_pow,mul_assoc]
  · intro v l
    rw [Matrix.trace, MvPolynomial.coeff_sum]
    apply abv_nonarchimedean_sum_le_const v.val (isNonarchimedean _ v.property) _ _ (by positivity)
    intro i _
    apply (nonarch_matrix_word_coeff_bound v.val (isNonarchimedean _ v.property) M
      (X v.val) (hX _) (hx' _) _ _ _ _).trans
    exact pow_le_pow_right₀ (hX _) (hD l)

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_trace_word_coefficients_le
