import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Rat.Cast.Order

/-!
# Integral factorial-normalized top Euler coefficient

The factorial times the leading coefficient of an integer-valued
polynomial is an integer. In positive top degree this gives the
standard lower bound of the reciprocal factorial.
-/

open Polynomial
open scoped fwdDiff

namespace GonalityDensity

theorem exists_int_eq_factorial_mul_coeff_of_intValues (Q : Polynomial ℚ) (d : ℕ)
    (hQ : Q.natDegree ≤ d) (hInt : ∀ m : ℕ, ∃ z : ℤ, Q.eval (m : ℚ) = z) :
    ∃ z : ℤ, (z : ℚ) = (d.factorial : ℚ) * Q.coeff d := by
  rcases lt_or_eq_of_le hQ with h₀ | h₁
  · exact ⟨0, by simp [Q.coeff_eq_zero_of_natDegree_lt h₀]⟩
  · subst d
    choose z hz using hInt
    let d := Q.natDegree
    refine ⟨∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - j) * d.choose j * z j, ?_⟩
    have h := congrFun (Q.fwdDiff_iter_degree_eq_factorial) (0 : ℚ)
    change (fwdDiff (1 : ℚ))^[d] Q.eval 0 = Q.coeff d * (d.factorial : ℚ) at h
    rw [fwdDiff_iter_eq_sum_shift] at h
    simp only [nsmul_eq_mul, mul_one, zero_add, hz, zsmul_eq_mul] at h
    push_cast at h
    push_cast
    simpa only [d, mul_comm (d.factorial : ℚ), mul_assoc] using h

theorem reciprocal_factorial_le_coeff_of_intValues (Q : Polynomial ℚ) (d : ℕ)
    (hQ : Q.natDegree ≤ d) (hInt : ∀ m : ℕ, ∃ z : ℤ, Q.eval (m : ℚ) = z)
    (hPos : 0 < Q.coeff d) : 1 / (d.factorial : ℚ) ≤ Q.coeff d := by
  obtain ⟨z, hz⟩ := exists_int_eq_factorial_mul_coeff_of_intValues Q d hQ hInt
  have hd : 0 < (d.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos d
  have hz₀ : 0 < (z : ℚ) := hz ▸ mul_pos hd hPos
  have hz₁ : (1 : ℤ) ≤ z := by exact_mod_cast hz₀
  rw [div_le_iff₀ hd, mul_comm, ← hz]
  exact_mod_cast hz₁

end GonalityDensity

#print axioms GonalityDensity.exists_int_eq_factorial_mul_coeff_of_intValues
#print axioms GonalityDensity.reciprocal_factorial_le_coeff_of_intValues
