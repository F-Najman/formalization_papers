import DensityMordellLangDeformedCriticalMinor
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! # The initial coefficient in the deformation parameter -/

namespace GonalityDensity

open MvPolynomial Finset Height
open scoped Polynomial

variable {k : Type*} [Field k] {r : ℕ}

/-- The minor puts the retained coordinate first and the deformation
parameter second. Swapping them lets us take univariate coefficients in
the deformation parameter. -/
noncomputable def deformationPolynomial (D : MvPolynomial (Fin ((r+1)+1)) k) :
    Polynomial (MvPolynomial (Fin (r+1)) k) :=
  finSuccEquiv k (r+1) (rename (Equiv.swap (0 : Fin ((r+1)+1)) (Fin.succ 0)) D)

/-- Extend weights on the retained coordinate and original parameters so
that the deformation parameter has weight zero. -/
def deformationWeight (w : Fin (r+1) → ℕ) : Fin ((r+1)+1) → ℕ :=
  (Fin.cases 0 w) ∘ Equiv.swap (0 : Fin ((r+1)+1)) (Fin.succ 0)

/-- Every coefficient in the deformation parameter has smaller retained
weighted degree than the original polynomial. -/
theorem weightedTotalDegree_deformationPolynomial_coeff_le
    (D : MvPolynomial (Fin ((r+1)+1)) k) (j : ℕ) (w : Fin (r+1) → ℕ) :
    ((deformationPolynomial D).coeff j).weightedTotalDegree w ≤
      D.weightedTotalDegree (deformationWeight w) := by
  classical
  let ρ := Equiv.swap (0 : Fin ((r+1)+1)) (Fin.succ 0)
  unfold deformationWeight
  rw [← weightedTotalDegree_rename_of_injective (P := D) (w := Fin.cases 0 w) ρ.injective]
  apply Finset.sup_le
  intro m hm
  have hh : m.cons j ∈ (rename ρ D).support := mem_support_coeff_finSuccEquiv.mp hm
  have he : Finsupp.weight (Fin.cases 0 w) (m.cons j) = Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply]
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
    rw [Fin.sum_univ_succ]
    simp [Finsupp.cons_succ]
  rw [← he]
  exact le_weightedTotalDegree _ hh

/-- Taking a coefficient selects only coefficients of the original
polynomial, after permuting its variables. -/
theorem logHeight_deformationPolynomial_coeff_le [AdmissibleAbsValues k]
    (D : MvPolynomial (Fin ((r+1)+1)) k) (j : ℕ) :
    ((deformationPolynomial D).coeff j).logHeight ≤ D.logHeight := by
  let ρ := Equiv.swap (0 : Fin ((r+1)+1)) (Fin.succ 0)
  rw [← MvPolynomial.logHeight_rename _ ρ.injective]
  exact logHeight_le_of_forall_exists_coeff_eq (fun m _ ↦
    ⟨m.cons j, finSuccEquiv_coeff_coeff m (rename ρ D) j⟩)

/-- A nonzero minor has a nonzero first coefficient in the deformation
parameter, without increasing its height or any retained weighted degree. -/
theorem deformationPolynomial_initial_ne_zero_and_bounds [AdmissibleAbsValues k]
    (D : MvPolynomial (Fin ((r+1)+1)) k) (hD : D ≠ 0) :
    let T := deformationPolynomial D
    let j := T.natTrailingDegree
    let D₀ := T.coeff j
    D₀ ≠ 0 ∧ (∀ l < j, T.coeff l = 0) ∧
      (∀ w, D₀.weightedTotalDegree w ≤ D.weightedTotalDegree (deformationWeight w)) ∧
      D₀.logHeight ≤ D.logHeight := by
  intro T j D₀
  have hT : T ≠ 0 := by
    unfold T deformationPolynomial
    exact (map_ne_zero_iff _ (finSuccEquiv k (r+1)).injective).mpr
      ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).mpr hD)
  exact ⟨Polynomial.coeff_natTrailingDegree_ne_zero.mpr hT,
    fun _ hl ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hl,
    weightedTotalDegree_deformationPolynomial_coeff_le D j,
    logHeight_deformationPolynomial_coeff_le D j⟩

end GonalityDensity

#print axioms GonalityDensity.deformationPolynomial_initial_ne_zero_and_bounds
