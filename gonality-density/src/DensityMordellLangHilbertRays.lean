import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Hilbert polynomials along rays

The degree-d coefficient along a ray is precisely the evaluation of
the dth homogeneous component at the ray's direction. This records how
the leading coefficient changes under the small perturbation used in
Rémond's weighted-section estimate.
-/

open Finset MvPolynomial

namespace GonalityDensity

noncomputable section

variable {σ R : Type*} [CommSemiring R]

/-- Specialize every variable to its ray direction times a common variable. -/
def polynomialRay (w : σ → R) : MvPolynomial σ R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (w i) * Polynomial.X)

theorem eval_polynomialRay (w : σ → R) (Q : MvPolynomial σ R) (x : R) :
    (polynomialRay w Q).eval x = MvPolynomial.eval (fun i => w i * x) Q := by
  change Polynomial.evalRingHom x (eval₂Hom Polynomial.C _ Q) = _
  rw [map_eval₂Hom]
  have h : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id R := by
    ext c
    simp
  rw [h]
  have hw : (fun i => Polynomial.evalRingHom x (Polynomial.C (w i) * Polynomial.X)) =
      fun i => w i * x := by
    funext i
    simp
  rw [hw]
  rfl

private theorem polynomialRay_monomial (w : σ → R) (a : σ →₀ ℕ) (c : R) :
    polynomialRay w (monomial a c) =
      Polynomial.C (c * a.prod (fun i n => w i ^ n)) * Polynomial.X ^ a.degree := by
  classical
  rw [polynomialRay, eval₂Hom_monomial]
  change Polynomial.C c * (∏ i ∈ a.support, (Polynomial.C (w i) * Polynomial.X) ^ a i) = _
  simp only [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C.map_pow]
  rw [← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← Polynomial.C.map_mul]
  rfl

/-- The coefficient of order d along a ray is the dth homogeneous piece. -/
theorem coeff_polynomialRay (w : σ → R) (Q : MvPolynomial σ R) (d : ℕ) :
    (polynomialRay w Q).coeff d = MvPolynomial.eval w (homogeneousComponent d Q) := by
  classical
  change Polynomial.lcoeff R d (polynomialRay w Q) = _
  conv_lhs => rw [Q.as_sum, map_sum, map_sum]
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply sum_congr rfl
  intro a ha
  rw [polynomialRay_monomial, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases h : a.degree = d
  · simp [h, MvPolynomial.eval_monomial]
  · simp [h, Ne.symm h]

theorem natDegree_polynomialRay_le (w : σ → R) (Q : MvPolynomial σ R) :
    (polynomialRay w Q).natDegree ≤ Q.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [coeff_polynomialRay, homogeneousComponent_eq_zero _ _ hd, map_zero]

end
end GonalityDensity

#print axioms GonalityDensity.eval_polynomialRay
#print axioms GonalityDensity.coeff_polynomialRay
#print axioms GonalityDensity.natDegree_polynomialRay_le
