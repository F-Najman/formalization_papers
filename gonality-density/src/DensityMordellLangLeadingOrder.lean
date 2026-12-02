import DensityMordellLangPolynomialGrowth

/-!
# Leading coefficient from eventual inequalities on integer arguments

A pointwise Hilbert function comparison beyond any fixed threshold
compares the coefficients of the highest possible degree.
-/

namespace GonalityDensity

/-- Two real polynomials of degree at most `d` have ordered degree-`d`
coefficients when they have ordered values at all large natural numbers. -/
theorem coeff_le_of_eventually_eval_le (P Q : Polynomial ℝ) (d : ℕ)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (N : ℕ)
    (hEval : ∀ n : ℕ, N ≤ n → P.eval (n : ℝ) ≤ Q.eval (n : ℝ)) : P.coeff d ≤ Q.coeff d := by
  by_contra! h
  let η := (P.coeff d - Q.coeff d) / 3
  have hη : 0 < η := by
    dsimp [η]
    linarith
  obtain ⟨p, hp⟩ := eventually_abs_eval_sub_coeff_pow_le P d hP η hη
  obtain ⟨q, hq⟩ := eventually_abs_eval_sub_coeff_pow_le Q d hQ η hη
  let n := max 1 (max N (max p q))
  have hn1 : 0 < n := Nat.zero_lt_one.trans_le (le_max_left ..)
  have hnp : p ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnq : q ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnN : N ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hLower := (abs_le.mp (hp n (by exact_mod_cast hnp))).1
  have hUpper := (abs_le.mp (hq n (by exact_mod_cast hnq))).2
  have hPower : 0 < (n : ℝ) ^ d := pow_pos (by exact_mod_cast hn1) d
  have hStrict : Q.coeff d + η < P.coeff d - η := by
    dsimp [η]
    linarith
  have hStrictValue := mul_lt_mul_of_pos_right hStrict hPower
  have hPoint := hEval n hnN
  linarith only [hLower, hUpper, hStrictValue, hPoint, hPower]

/-- A power bound on the absolute values at large natural arguments
bounds the degree of the polynomial. -/
theorem natDegree_le_of_eventually_abs_eval_le_mul_pow
    (P : Polynomial ℝ) (r N : ℕ) (C : ℝ)
    (hEval : ∀ n : ℕ, N ≤ n → |P.eval (n : ℝ)| ≤ C * (n : ℝ) ^ r) :
    P.natDegree ≤ r := by
  by_contra! h
  let d := P.natDegree
  have hd : r + 1 ≤ d := h
  have hP : P ≠ 0 := by rintro rfl; simp at h
  let η := |P.coeff d| / 2
  have hη : 0 < η := half_pos (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP))
  obtain ⟨m, hm⟩ := eventually_abs_eval_sub_coeff_pow_le P d le_rfl η hη
  obtain ⟨s, hs⟩ := exists_nat_gt (C / η)
  let n := max 1 (max N (max m s))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from le_max_left _ _)
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hnm : m ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hns : s ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnN : N ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C < η * (n : ℝ) := by
    rw [mul_comm, ← div_lt_iff₀ hη]
    exact hs.trans_le (by exact_mod_cast hns)
  have hPow : 0 < (n : ℝ) ^ r := pow_pos hn0 r
  have hGrowth : C * (n : ℝ) ^ r < η * (n : ℝ) ^ d := calc
    _ < (η * (n : ℝ)) * (n : ℝ) ^ r := mul_lt_mul_of_pos_right hC hPow
    _ = η * (n : ℝ) ^ (r + 1) := by rw [pow_succ']; ring
    _ ≤ η * (n : ℝ) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hd) hη.le
  have hApprox := hm n (by exact_mod_cast hnm)
  have hSum := abs_sub_le (P.coeff d * (n : ℝ) ^ d) (P.eval (n : ℝ)) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg hn0.le _), abs_sub_comm] at hSum
  have hEval' := hEval n hnN
  have hTwice : |P.coeff d| * (n : ℝ) ^ d = 2 * (η * (n : ℝ) ^ d) := by
    dsimp [η]
    ring
  linarith only [hApprox, hEval', hSum, hTwice, hGrowth]

end GonalityDensity

#print axioms GonalityDensity.coeff_le_of_eventually_eval_le

#print axioms GonalityDensity.natDegree_le_of_eventually_abs_eval_le_mul_pow
