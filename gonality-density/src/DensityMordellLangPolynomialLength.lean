import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic

/-!
# Polynomial length at an absolute value

The sum of the absolute values of the coefficients is submultiplicative.
Using length rather than the largest coefficient keeps the constants in
iterated differentiation exponential after factorial normalization.
-/

open MvPolynomial Finset

namespace GonalityDensity

noncomputable section

variable {k σ : Type*} [Field k]

/-- The sum of the absolute values of the nonzero coefficients. -/
def polynomialLength (v : AbsoluteValue k ℝ) (P : MvPolynomial σ k) : ℝ :=
  ∑ m ∈ P.support, v (P.coeff m)

theorem polynomialLength_nonneg (v : AbsoluteValue k ℝ) (P : MvPolynomial σ k) :
    0 ≤ polynomialLength v P :=
  sum_nonneg fun _ _ => v.nonneg _

@[simp]
theorem polynomialLength_zero (v : AbsoluteValue k ℝ) :
    polynomialLength v (0 : MvPolynomial σ k) = 0 := by simp [polynomialLength]

@[simp]
theorem polynomialLength_monomial (v : AbsoluteValue k ℝ) (m : σ →₀ ℕ) (c : k) :
    polynomialLength v (monomial m c) = v c := by
  classical
  by_cases h : c = 0
  · simp [h]
  · simp [polynomialLength, support_monomial, h]

@[simp]
theorem polynomialLength_C (v : AbsoluteValue k ℝ) (c : k) :
    polynomialLength v (C c : MvPolynomial σ k) = v c :=
  polynomialLength_monomial v 0 c

@[simp]
theorem polynomialLength_neg (v : AbsoluteValue k ℝ) (P : MvPolynomial σ k) :
    polynomialLength v (-P) = polynomialLength v P := by
  unfold polynomialLength
  simp only [support_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, map_neg_eq_map]

private theorem polynomialLength_eq_sum_of_support_subset (v : AbsoluteValue k ℝ)
    (P : MvPolynomial σ k) (S : Finset (σ →₀ ℕ)) (hS : P.support ⊆ S) :
    polynomialLength v P = ∑ m ∈ S, v (P.coeff m) := by
  refine sum_subset hS (fun m _ hm => ?_)
  rw [notMem_support_iff.mp hm, map_zero]

theorem polynomialLength_add_le (v : AbsoluteValue k ℝ) (P Q : MvPolynomial σ k) :
    polynomialLength v (P + Q) ≤ polynomialLength v P + polynomialLength v Q := by
  classical
  let S := P.support ∪ Q.support
  rw [polynomialLength_eq_sum_of_support_subset v (P + Q) S support_add,
    polynomialLength_eq_sum_of_support_subset v P S subset_union_left,
    polynomialLength_eq_sum_of_support_subset v Q S subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun m _ => by rw [AddMonoidAlgebra.coeff_add]; exact v.add_le _ _

theorem polynomialLength_sub_le (v : AbsoluteValue k ℝ) (P Q : MvPolynomial σ k) :
    polynomialLength v (P - Q) ≤ polynomialLength v P + polynomialLength v Q := by
  rw [sub_eq_add_neg]
  simpa only [polynomialLength_neg] using polynomialLength_add_le v P (-Q)

theorem polynomialLength_sum_le {I : Type*} (v : AbsoluteValue k ℝ)
    (T : Finset I) (P : I → MvPolynomial σ k) :
    polynomialLength v (∑ i ∈ T, P i) ≤ ∑ i ∈ T, polynomialLength v (P i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (polynomialLength_add_le _ _ _).trans (add_le_add_right ih _)

theorem polynomialLength_mul_le (v : AbsoluteValue k ℝ) (P Q : MvPolynomial σ k) :
    polynomialLength v (P * Q) ≤ polynomialLength v P * polynomialLength v Q := by
  classical
  calc
    polynomialLength v (P * Q) =
        polynomialLength v (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
      have E : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b) := by
        calc
          P * Q = (∑ a ∈ P.support, monomial a (P.coeff a)) *
              (∑ b ∈ Q.support, monomial b (Q.coeff b)) := by
            rw [← P.as_sum, ← Q.as_sum]
          _ = _ := by
            simp only [sum_mul, mul_sum, monomial_mul_monomial]
            exact sum_comm
      rw [E]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          polynomialLength v (monomial (a + b) (P.coeff a * Q.coeff b)) :=
      (polynomialLength_sum_le _ _ _).trans <|
        sum_le_sum fun _ _ => polynomialLength_sum_le _ _ _
    _ = polynomialLength v P * polynomialLength v Q := by
      simp only [polynomialLength_monomial, map_mul, ← mul_sum]
      simp only [polynomialLength, sum_mul]

theorem polynomialLength_pderiv_le (v : AbsoluteValue k ℝ) (P : MvPolynomial σ k) (i : σ)
    {D : ℕ} (hD : P.totalDegree ≤ D) :
    polynomialLength v (pderiv i P) ≤ (D : ℝ) * polynomialLength v P := by
  classical
  calc
    polynomialLength v (pderiv i P) =
        polynomialLength v (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
      congr 1
      rw [← map_sum, ← as_sum]
    _ ≤ ∑ a ∈ P.support, polynomialLength v (pderiv i (monomial a (P.coeff a))) :=
      polynomialLength_sum_le _ _ _
    _ ≤ (D : ℝ) * polynomialLength v P := by
      rw [polynomialLength, mul_sum]
      apply sum_le_sum
      intro a ha
      rw [pderiv_monomial, polynomialLength_monomial, map_mul, mul_comm]
      have h := (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree P i).trans hD)
      exact mul_le_mul_of_nonneg_right ((v.apply_nat_le_self (a i)).trans (by exact_mod_cast h))
        (v.nonneg _)

/-- The restriction of an absolute value along a field embedding. -/
def pullbackAbsoluteValue {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (g : k →+* F) :
    AbsoluteValue k ℝ where
  toFun t := v (g t)
  map_mul' a b := by simp only [map_mul]
  nonneg' t := v.nonneg (g t)
  eq_zero' t := (v.eq_zero' (g t)).trans (map_eq_zero_iff g g.injective)
  add_le' a b := by simpa only [map_add] using v.add_le (g a) (g b)

/-- The absolute value of a specialization at integral coordinates is
bounded by the length computed with the restricted absolute value. -/
theorem abv_eval₂_le_polynomialLength {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (g : k →+* F) (P : MvPolynomial σ k) (x : σ → F) (hx : ∀ i, v (x i) ≤ 1) :
    v (eval₂ g x P) ≤ polynomialLength (pullbackAbsoluteValue v g) P := by
  classical
  rw [eval₂_eq]
  refine (v.sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [map_mul, map_prod]
  refine mul_le_of_le_one_right (v.nonneg _) ?_
  exact prod_le_one₀ (fun i _ => v.nonneg _) (fun i _ => by
    rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hx _))

theorem abv_eval_le_polynomialLength (v : AbsoluteValue k ℝ) (P : MvPolynomial σ k)
    (x : σ → k) (hx : ∀ i, v (x i) ≤ 1) : v (eval x P) ≤ polynomialLength v P :=
  abv_eval₂_le_polynomialLength v (RingHom.id k) P x hx

end
end GonalityDensity

#print axioms GonalityDensity.polynomialLength_mul_le
#print axioms GonalityDensity.polynomialLength_pderiv_le
#print axioms GonalityDensity.abv_eval_le_polynomialLength
#print axioms GonalityDensity.abv_eval₂_le_polynomialLength
