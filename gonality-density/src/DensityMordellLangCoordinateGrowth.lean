import DensityMordellLangPolynomialLength
import DensityMordellLangImplicitNonarchimedean
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Local polynomial growth at arbitrary affine coordinates

One bound on all coordinate absolute values controls evaluation by
its power to the total degree. At a finite place only the greatest
coefficient bound is needed.
-/

open Finset Finsupp MvPolynomial

namespace GonalityDensity

noncomputable section

variable {k F σ : Type*} [Field k] [Field F]

private theorem abv_monomialFactor_le_of_coordinateBound (v : AbsoluteValue F ℝ)
    (x : σ → F) (M : ℝ) (hx : ∀ i, v (x i) ≤ M) (m : σ →₀ ℕ) :
    v (∏ i ∈ m.support, x i ^ m i) ≤ M ^ m.degree := by
  rw [map_prod]
  calc
    _ ≤ ∏ i ∈ m.support, M ^ m i := prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (hx i) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- At any place, evaluation is bounded by coefficient length times
the coordinate bound raised to the total degree. -/
theorem abv_eval₂_le_polynomialLength_mul_coordinate_pow (v : AbsoluteValue F ℝ)
    (f : k →+* F) (P : MvPolynomial σ k) (x : σ → F) (M : ℝ) (hM : 1 ≤ M)
    (hx : ∀ i, v (x i) ≤ M) :
    v (eval₂ f x P) ≤ polynomialLength (pullbackAbsoluteValue v f) P * M ^ P.totalDegree := by
  rw [MvPolynomial.eval₂_eq, polynomialLength, Finset.sum_mul]
  refine (v.sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [map_mul]
  have hd : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  have h := (abv_monomialFactor_le_of_coordinateBound v x M hx m).trans
    (pow_le_pow_right₀ hM hd)
  exact mul_le_mul_of_nonneg_left h (v.nonneg _)

/-- At a finite place one can replace the coefficient length by a
common bound on the individual coefficients. -/
theorem abv_nonarchimedean_eval_le_coeffBound_mul_coordinate_pow
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (P : MvPolynomial σ F)
    (x : σ → F) (M C : ℝ) (hM : 1 ≤ M) (hx : ∀ i, v (x i) ≤ M)
    (hC : ∀ m, v (P.coeff m) ≤ C) : v (eval x P) ≤ C * M ^ P.totalDegree := by
  have hC₀ := (v.nonneg (P.coeff 0)).trans (hC 0)
  have hM₀ := zero_le_one.trans hM
  rw [MvPolynomial.eval_eq]
  refine abv_nonarchimedean_sum_le_const v hv _ _ (mul_nonneg hC₀ (pow_nonneg hM₀ _)) ?_
  intro m hm
  rw [map_mul]
  have hd : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  have h := (abv_monomialFactor_le_of_coordinateBound v x M hx m).trans (pow_le_pow_right₀ hM hd)
  exact mul_le_mul (hC m) h (v.nonneg _) hC₀

private theorem abv_nat_le_one (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (n : ℕ) :
    v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hv _ _).trans (max_le ih (by simp))

private theorem totalDegree_hasseDeriv_le_self (P : MvPolynomial σ F) (d : σ →₀ ℕ) :
    (hasseDeriv d P).totalDegree ≤ P.totalDegree := by
  classical
  apply Finset.sup_le
  intro m hm
  have hm₀ := MvPolynomial.mem_support_iff.mp hm
  rw [hasseDeriv_coeff] at hm₀
  exact (Finsupp.degree_mono (le_self_add : m ≤ m + d)).trans
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm₀)))

/-- Translating by arbitrary coordinates multiplies the finite-place
coefficient bound by at most the coordinate radius to the total degree. -/
theorem abv_coeff_taylor_le_coeffBound_mul_coordinate_pow
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (P : MvPolynomial σ F)
    (x : σ → F) (M C : ℝ) (hM : 1 ≤ M) (hx : ∀ i, v (x i) ≤ M)
    (hC : ∀ m, v (P.coeff m) ≤ C) (d : σ →₀ ℕ) :
    v ((taylor x P).coeff d) ≤ C * M ^ P.totalDegree := by
  rw [coeff_taylor]
  have hC' (m : σ →₀ ℕ) : v ((hasseDeriv d P).coeff m) ≤ C := by
    rw [hasseDeriv_coeff, map_mul, mul_comm]
    exact (mul_le_of_le_one_right (v.nonneg _) (abv_nat_le_one v hv _)).trans (hC _)
  refine (abv_nonarchimedean_eval_le_coeffBound_mul_coordinate_pow v hv
    (hasseDeriv d P) x M C hM hx hC').trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (totalDegree_hasseDeriv_le_self _ _))
    ((v.nonneg (P.coeff 0)).trans (hC 0))

end
end GonalityDensity

#print axioms GonalityDensity.abv_eval₂_le_polynomialLength_mul_coordinate_pow
#print axioms GonalityDensity.abv_nonarchimedean_eval_le_coeffBound_mul_coordinate_pow
#print axioms GonalityDensity.abv_coeff_taylor_le_coeffBound_mul_coordinate_pow
