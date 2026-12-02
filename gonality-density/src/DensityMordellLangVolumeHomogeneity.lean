import DensityMordellLangHilbertRays
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The polynomial consequence of coordinatewise weight degrees

For a homogeneous intersection polynomial, bounding each weight
degree by twice its factor dimension forces the required monomial.
The statement applies once the geometric coordinate bounds have been
established.
-/

open Finset Finsupp MvPolynomial

namespace GonalityDensity

noncomputable section

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- Homogeneity and separate upper degree bounds that sum to the
homogeneous degree force all coefficients except the indicated one to vanish. -/
theorem eq_monomial_of_isHomogeneous_of_degreeOf_le
    (Q : MvPolynomial σ R) (a : σ →₀ ℕ) (hQ : Q.IsHomogeneous a.degree)
    (hD : ∀ i, Q.degreeOf i ≤ a i) : Q = MvPolynomial.monomial a (Q.coeff a) := by
  classical
  have hSupport (m : σ →₀ ℕ) (hm : m ∈ Q.support) : m = a := by
    have hSum : (∑ i, m i) = ∑ i, a i := by
      have h := (hQ.degree_eq_sum_deg_support hm).symm
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at h
      exact h
    have hLe (i : σ) : m i ≤ a i := (MvPolynomial.monomial_le_degreeOf i hm).trans (hD i)
    ext i
    by_contra h
    have hLt : m i < a i := lt_of_le_of_ne (hLe i) h
    have hat : (∑ j, m j) < ∑ j, a j :=
      Finset.sum_lt_sum (fun j _ => hLe j) ⟨i, Finset.mem_univ i, hLt⟩
    exact (ne_of_lt hat) hSum
  by_cases h : a ∈ Q.support
  · have hS : Q.support = {a} := by
      refine Finset.Subset.antisymm (fun m hm => Finset.mem_singleton.mpr (hSupport m hm)) ?_
      intro m hm
      rwa [Finset.mem_singleton.mp hm]
    conv_lhs => rw [Q.as_sum, hS, Finset.sum_singleton]
  · have hS : Q.support = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      exact h (hSupport m hm ▸ hm)
    conv_lhs => rw [Q.as_sum, hS, Finset.sum_empty]
    rw [MvPolynomial.notMem_support_iff.mp h, MvPolynomial.monomial_zero]

/-- Under the same conditions the evaluation at the weights scales its
value at unit weights by the product of the prescribed powers. -/
theorem eval_eq_eval_one_mul_prod_of_isHomogeneous_of_degreeOf_le
    (Q : MvPolynomial σ R) (a : σ →₀ ℕ) (hQ : Q.IsHomogeneous a.degree)
    (hD : ∀ i, Q.degreeOf i ≤ a i) (w : σ → R) :
    MvPolynomial.eval w Q = MvPolynomial.eval (fun _ => 1) Q * ∏ i, w i ^ a i := by
  rw [eq_monomial_of_isHomogeneous_of_degreeOf_le Q a hQ hD]
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_pow]
  simp [Finsupp.prod]

/-- Substitute the weight forms into the appropriate homogeneous
component of the Euler polynomial. -/
def leadingWeightPolynomial {ι : Type*} (Q : MvPolynomial ι R)
    (p : ι → MvPolynomial σ R) (d : ℕ) : MvPolynomial σ R :=
  MvPolynomial.aeval p (homogeneousComponent d Q)

omit [Fintype σ] in
theorem isHomogeneous_leadingWeightPolynomial {ι : Type*} (Q : MvPolynomial ι R)
    (p : ι → MvPolynomial σ R) (d t : ℕ) (hp : ∀ i, (p i).IsHomogeneous t) :
    (leadingWeightPolynomial Q p d).IsHomogeneous (t * d) :=
  (homogeneousComponent_isHomogeneous d Q).aeval p hp

omit [Fintype σ] in
/-- The leading coefficient computed along the Euler ray is the value
of its homogeneous weight polynomial. -/
theorem coeff_polynomialRay_eq_eval_leadingWeightPolynomial {ι : Type*} (Q : MvPolynomial ι R)
    (p : ι → MvPolynomial σ R) (d : ℕ) (w : σ → R) :
    (polynomialRay (fun i => MvPolynomial.eval w (p i)) Q).coeff d =
      MvPolynomial.eval w (leadingWeightPolynomial Q p d) := by
  rw [coeff_polynomialRay]
  let e : MvPolynomial σ R →ₐ[R] R := MvPolynomial.aeval w
  simpa only [leadingWeightPolynomial, MvPolynomial.aeval_eq_eval, e] using
    (MvPolynomial.comp_aeval_apply p e (homogeneousComponent d Q)).symm

end
end GonalityDensity

#print axioms GonalityDensity.eq_monomial_of_isHomogeneous_of_degreeOf_le
#print axioms GonalityDensity.eval_eq_eval_one_mul_prod_of_isHomogeneous_of_degreeOf_le
#print axioms GonalityDensity.isHomogeneous_leadingWeightPolynomial
#print axioms GonalityDensity.coeff_polynomialRay_eq_eval_leadingWeightPolynomial
