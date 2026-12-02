import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul

namespace GonalityDensity

open Matrix MvPolynomial Finset

/-- Coordinate degree of an entry in a product of polynomial matrices. -/
theorem degreeOf_matrix_word_le {k σ J ι : Type*} [CommRing k] [Fintype J] [DecidableEq J]
    (M : ι → Matrix J J (MvPolynomial σ k)) (z : σ) (D : ℕ)
    (hM : ∀ l i j, (M l i j).degreeOf z ≤ D)
    (w : List ι) (i j : J) :
    (((w.map M).prod) i j).degreeOf z ≤ w.length * D := by
  induction w generalizing i j with
  | nil =>
    classical
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro t _
    rw [List.length_cons, Nat.succ_mul, add_comm]
    exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hM l i t) (ih t j))

/-- Taking the trace does not increase the degree bound for a matrix word. -/
theorem degreeOf_trace_matrix_word_le {k σ J ι : Type*}
    [CommRing k] [Fintype J] [DecidableEq J]
    (M : ι → Matrix J J (MvPolynomial σ k)) (z : σ) (D : ℕ)
    (hM : ∀ l i j, (M l i j).degreeOf z ≤ D) (w : List ι) :
    ((w.map M).prod.trace).degreeOf z ≤ w.length * D := by
  unfold Matrix.trace
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro i _
  exact degreeOf_matrix_word_le M z D hM w i i

end GonalityDensity

#print axioms GonalityDensity.degreeOf_trace_matrix_word_le
