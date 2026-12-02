import DensityMordellLangScaledMultiplicationEliminant
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Abv.Coeff

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial

/-- The eliminant obtained by scaling the argument of a characteristic
polynomial is the determinant of the corresponding polynomial pencil. -/
theorem scaled_multiplication_eliminant_eq_det
    {k I : Type*} [CommRing k] [Fintype I] [DecidableEq I] {n : ℕ}
    (δ : MvPolynomial (Fin n) k) (M : Matrix I I (MvPolynomial (Fin n) k)) :
    (finSuccEquiv k n).symm (M.charpoly.comp (Polynomial.C δ * Polynomial.X)) =
      (diagonal (fun _ : I ↦ rename Fin.succ δ * X 0) -
        M.map (rename Fin.succ)).det := by
  let R := MvPolynomial (Fin n) k
  let e := finSuccEquiv k n
  let F : Polynomial R →+* MvPolynomial (Fin (n+1)) k :=
    e.symm.toRingEquiv.toRingHom.comp
      (Polynomial.aeval (Polynomial.C δ * Polynomial.X)).toRingHom
  have hCE (a : R) : e.symm (Polynomial.C a) = rename Fin.succ a := by
    apply e.injective
    rw [e.apply_symm_apply]
    change Polynomial.C a = finSuccEquiv k n (rename Fin.succ a)
    induction a using MvPolynomial.induction_on with
    | C x => simp [MvPolynomial.finSuccEquiv_apply]
    | add f g hf hg => simp only [map_add, ← hf, ← hg]
    | mul_X f i hf =>
      simp only [map_mul, rename_X, finSuccEquiv_X_succ, ← hf]
  have hC (a : R) : F (Polynomial.C a) = rename Fin.succ a := by
    change e.symm (Polynomial.aeval (Polynomial.C δ * Polynomial.X) (Polynomial.C a)) = _
    rw [Polynomial.aeval_C, Polynomial.algebraMap_apply, hCE]
    rfl
  have hX : F Polynomial.X = rename Fin.succ δ * X 0 := by
    change e.symm (Polynomial.aeval (Polynomial.C δ * Polynomial.X) Polynomial.X) = _
    rw [Polynomial.aeval_X,map_mul,hCE]
    exact congrArg (rename Fin.succ δ * ·) (e.symm_apply_eq.mpr (finSuccEquiv_X_zero.symm))
  change F M.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar, hX, hC, Matrix.diagonal_apply, h]

/-- A common coordinate degree cap for all entries of a polynomial
pencil bounds the coordinate degrees of its determinant. -/
theorem degreeOf_det_le_card_mul_of_entries {k σ I : Type*}
    [CommRing k] [Fintype I] [DecidableEq I]
    (M : Matrix I I (MvPolynomial σ k)) (z : σ) (D : ℕ)
    (hM : ∀ i j, (M i j).degreeOf z ≤ D) :
    M.det.degreeOf z ≤ Fintype.card I * D := by
  classical
  rw [Matrix.det_apply]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro π _
  have hh : (∏ i : I, M (π i) i).degreeOf z ≤ Fintype.card I * D := by
    apply (degreeOf_prod_le _ _ _).trans
    have hsum := Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ hM (π i) i)
    simpa using hsum
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simpa [h, degreeOf_neg] using hh

end GonalityDensity

#print axioms GonalityDensity.scaled_multiplication_eliminant_eq_det
#print axioms GonalityDensity.degreeOf_det_le_card_mul_of_entries
