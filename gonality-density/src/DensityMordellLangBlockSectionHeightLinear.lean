import DensityMordellLangDenominatorFreeBlockSection

namespace GonalityDensity

open Finset Height AdmissibleAbsValues

/-- The archimedean overhead of the trailing-characteristic-polynomial
construction is linear in the total word length within fixed budgets. -/
theorem blockSectionArchimedeanCost_le_linear
    {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ} (block : Fin r → κ)
    (d : κ → ℕ) (E : Fin r → ℕ) (E₀ M : ℕ) (hM : 1 ≤ M)
    (hE : ∀ t, E t ≤ E₀) (nJ : ℕ)
    (hJ : nJ ≤ M ^ (1 + ∑ i, d i))
    (p : κ → ℕ) (hp : ∀ i, p i ≤ M) :
    let w := ∑ i, d i
    let D := ∑ t : Fin r, d (block t) * E t
    let e := fun i ↦ ∑ t : Fin r, (if i = block t then E t else 0)
    let Q : ℝ := max 1 nJ * ∏ i, (2 : ℝ) ^ (d i * e i) * (↑(max 1 (p i)) : ℝ) ^ d i
    Real.log ↑(2^D+1 : ℕ) + Real.log (2*Q) ≤
      (1+w) * (2 * Real.log 2 + 2 * Real.log M + (2 * r * E₀ : ℕ) * Real.log 2) := by
  classical
  intro w D e Q
  have hw (i : κ) : d i ≤ w := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have he (i : κ) : e i ≤ r*E₀ := by
    calc
      _ ≤ ∑ t : Fin r, E₀ := Finset.sum_le_sum (fun t _ ↦ by split_ifs; exacts [hE t,Nat.zero_le _])
      _ = _ := by simp
  have hD : D ≤ r*E₀*w := by
    calc
      _ ≤ ∑ _ : Fin r, w*E₀ :=
        Finset.sum_le_sum (fun t _ ↦ Nat.mul_le_mul (hw (block t)) (hE t))
      _ = _ := by simp; ring
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hlogD : Real.log ↑(2^D+1 : ℕ) ≤ (D+1) * Real.log 2 := by
    have hh : 2^D+1 ≤ 2^(D+1) := by
      rw [pow_succ]
      have h := Nat.one_le_pow D 2 (by decide)
      omega
    refine (Real.log_le_log (by positivity) (show (↑(2^D+1 : ℕ) : ℝ) ≤ 2^(D+1) by exact_mod_cast hh)).trans_eq ?_
    rw [Real.log_pow]
    push_cast
    ring
  have hJ' : max 1 nJ ≤ M ^ (1+w) := max_le (Nat.one_le_pow _ _ hM) hJ
  have hlogJ : Real.log ↑(max 1 nJ) ≤ (1+w) * Real.log M := by
    refine (Real.log_le_log (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 nJ))
      (show (↑(max 1 nJ) : ℝ) ≤ (M:ℝ)^(1+w) by exact_mod_cast hJ')).trans_eq ?_
    rw [Real.log_pow]
    push_cast
    ring
  have hlogP (i : κ) : Real.log ↑(max 1 (p i)) ≤ Real.log M :=
    Real.log_le_log (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (p i)))
      (by exact_mod_cast max_le hM (hp i))
  have hlogProd : (∑ i, ((d i * e i : ℕ) * Real.log 2 + d i * Real.log ↑(max 1 (p i)))) ≤
      w * ((r*E₀ : ℕ) * Real.log 2 + Real.log M) := by
    calc
      _ ≤ ∑ i, (d i:ℝ) * ((r*E₀ : ℕ) * Real.log 2 + Real.log M) := by
        apply Finset.sum_le_sum
        intro i _
        have hh := mul_le_mul_of_nonneg_right (show (e i:ℝ) ≤ (r*E₀ : ℕ) by exact_mod_cast he i) hlog2
        rw [Nat.cast_mul]
        calc
          _ = (d i:ℝ) * ((e i:ℝ)*Real.log 2 + Real.log ↑(max 1 (p i))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hh (hlogP i)) (by positivity)
      _ = _ := by rw [← Finset.sum_mul]; push_cast; simp [w]
  have hlogQ : Real.log (2*Q) = Real.log 2 + Real.log ↑(max 1 nJ) +
      (∑ i, ((d i*e i : ℕ) * Real.log 2 + d i * Real.log ↑(max 1 (p i)))) := by
    have hPos (i : κ) : (0:ℝ) < ↑(max 1 (p i)) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (p i))
    have hPosJ : (0:ℝ) < ↑(max 1 nJ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 nJ)
    have hPos' (i : κ) : 0 < (2:ℝ)^(d i*e i) * (↑(max 1 (p i)):ℝ) ^ d i :=
      mul_pos (pow_pos (by norm_num) _) (pow_pos (hPos i) _)
    change Real.log (2 * (↑(max 1 nJ) * ∏ i, (2:ℝ)^(d i*e i) * (↑(max 1 (p i)):ℝ)^d i)) = _
    rw [← mul_assoc,Real.log_mul (mul_ne_zero (by norm_num) hPosJ.ne')
      (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (hPos' i).ne')),
      Real.log_mul (by norm_num) hPosJ.ne',
      Real.log_prod (fun i _ ↦ (hPos' i).ne')]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (hPos i).ne'),
      Real.log_pow,Real.log_pow]
  rw [hlogQ]
  have hDD := mul_le_mul_of_nonneg_right
    (show (D:ℝ) ≤ (r*E₀*w : ℕ) by exact_mod_cast hD) hlog2
  have hWW : (0:ℝ) ≤ w := by positivity
  have hEE : 0 ≤ (r:ℝ)*E₀*Real.log 2 := by positivity
  push_cast at hDD hlogProd hlogD hlogJ ⊢
  nlinarith only [hlogD,hlogJ,hlogProd,hDD,hEE,hlogM,
    mul_nonneg hWW hlogM, mul_nonneg hWW hlog2]

end GonalityDensity

#print axioms GonalityDensity.blockSectionArchimedeanCost_le_linear
