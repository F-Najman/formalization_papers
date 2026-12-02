import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds from a section polynomial

The coefficient of the top power determines the leading asymptotic
uniformly over all sufficiently large positive arguments.
-/

open Finset

namespace GonalityDensity

noncomputable section

theorem abs_eval_sub_coeff_pow_le (Q : Polynomial ℝ) (d : ℕ) (hQ : Q.natDegree ≤ d)
    {x : ℝ} (hx : 1 ≤ x) :
    |Q.eval x - Q.coeff d * x ^ d| ≤ (∑ j ∈ range d, |Q.coeff j|) * x ^ (d - 1) := by
  rw [Q.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hQ), Finset.sum_range_succ,
    add_sub_cancel_right, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx₀ _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by
    have := Finset.mem_range.mp hj
    omega)) (abs_nonneg _)

/-- The threshold works for every real argument above it, so one choice
controls all the twists that occur in the Cartier-restriction sum. -/
theorem eventually_abs_eval_sub_coeff_pow_le (Q : Polynomial ℝ) (d : ℕ)
    (hQ : Q.natDegree ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ n : ℕ, ∀ x : ℝ, (n : ℝ) ≤ x →
      |Q.eval x - Q.coeff d * x ^ d| ≤ η * x ^ d := by
  let C := ∑ j ∈ range d, |Q.coeff j|
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (C / η))
  refine ⟨n, fun x hx => ?_⟩
  have hX : 1 ≤ x := ((le_max_left _ _).trans hn.le).trans hx
  have hX₀ : 0 ≤ x := zero_le_one.trans hX
  have hCx : C ≤ η * x := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact ((le_max_right _ _).trans hn.le).trans hx
  refine (abs_eval_sub_coeff_pow_le Q d hQ hX).trans ?_
  cases d with
  | zero => simp [hη.le]
  | succ d =>
    rw [Nat.add_sub_cancel, pow_succ]
    calc
      _ ≤ (η * x) * x ^ d := mul_le_mul_of_nonneg_right hCx (pow_nonneg hX₀ _)
      _ = _ := by ring

end
end GonalityDensity

#print axioms GonalityDensity.abs_eval_sub_coeff_pow_le
#print axioms GonalityDensity.eventually_abs_eval_sub_coeff_pow_le
