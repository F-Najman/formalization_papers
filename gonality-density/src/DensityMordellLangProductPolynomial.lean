import TauCeti.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic

/-!
# Leading coefficient of a weighted product polynomial

Scaling the argument of each factor multiplies its top coefficient
by the corresponding power of the weight. At the sum of the degree
bounds, the product coefficient is the product of those terms.
-/

open Finset Polynomial

namespace GonalityDensity

noncomputable section

variable {R : Type*} [CommSemiring R]

/-- The polynomial with its variable scaled by the indicated factor. -/
def scaledArgumentPolynomial (P : Polynomial R) (a : R) : Polynomial R :=
  P.comp (Polynomial.C a * Polynomial.X)

@[simp]
theorem eval_scaledArgumentPolynomial (P : Polynomial R) (a x : R) :
    (scaledArgumentPolynomial P a).eval x = P.eval (a * x) := by
  simp [scaledArgumentPolynomial]

theorem coeff_scaledArgumentPolynomial (P : Polynomial R) (a : R) (d : ℕ) :
    (scaledArgumentPolynomial P a).coeff d = a ^ d * P.coeff d := by
  classical
  unfold scaledArgumentPolynomial
  change (P.eval₂ Polynomial.C (Polynomial.C a * Polynomial.X)).coeff d = _
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single d]
  · rw [ite_eq_left rfl, mul_comm]
  · intro b _ hbd
    simp [Ne.symm hbd]
  · intro hd
    simp [Polynomial.notMem_support_iff.mp hd]

theorem natDegree_scaledArgumentPolynomial_le (P : Polynomial R) (a : R) :
    (scaledArgumentPolynomial P a).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [coeff_scaledArgumentPolynomial, Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero]

/-- The product formula for the top coefficient allows the leading
coefficient of an individual factor to vanish. -/
theorem coeff_prod_scaledArgumentPolynomial {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial R) (w : ι → R) (d : ι → ℕ) (hP : ∀ i ∈ S, (P i).natDegree ≤ d i) :
    (∏ i ∈ S, scaledArgumentPolynomial (P i) (w i)).coeff (∑ i ∈ S, d i) =
      ∏ i ∈ S, w i ^ d i * (P i).coeff (d i) := by
  rw [Polynomial.coeff_prod_sum_eq_of_natDegree_le]
  · simp only [coeff_scaledArgumentPolynomial]
  · intro i hi
    exact (natDegree_scaledArgumentPolynomial_le _ _).trans (hP i hi)

/-- Agreement on all sufficiently large natural arguments determines
the section polynomial uniquely. -/
theorem polynomial_eq_of_eventually_eval_nat_eq (P Q : Polynomial ℝ) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, P.eval (n : ℝ) = Q.eval (n : ℝ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f (n : ℕ) : ℝ := ((n + n₀ : ℕ) : ℝ)
  have hf : Function.Injective f := by
    intro a b h
    have h' : a + n₀ = b + n₀ := Nat.cast_injective (R := ℝ) h
    omega
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨n, rfl⟩
  exact h (n + n₀) (Nat.le_add_left _ _)

end
end GonalityDensity

#print axioms GonalityDensity.coeff_prod_scaledArgumentPolynomial
#print axioms GonalityDensity.polynomial_eq_of_eventually_eval_nat_eq
