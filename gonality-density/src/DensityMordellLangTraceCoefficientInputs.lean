import DensityMordellLangSelectedTraceNormalization
import DensityMordellLangMultiplicationLinearCombinationHeight
import DensityMordellLangMultivariateFactorHeight

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues

/-- Coordinate degree caps bound the total degree by their sum. -/
theorem totalDegree_le_sum_degreeCaps {k τ : Type*} [CommRing k] [Fintype τ]
    (F : MvPolynomial τ k) (d : τ → ℕ) (h : ∀ i, F.degreeOf i ≤ d i) :
    F.totalDegree ≤ ∑ i, d i := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro a ha
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_le_sum fun i _ ↦ (le_degreeOf_of_mem_support i ha).trans (h i)

/-- The polynomial coefficients in the retained variable inherit the
individual parameter degree caps of the multivariate multiplier. -/
theorem degreeOf_coeff_finSuccEquiv_le {k : Type*} [CommRing k] {r : ℕ}
    (F : MvPolynomial (Fin (r+1)) k) (j : ℕ) (i : Fin r) :
    ((finSuccEquiv k r F).coeff j).degreeOf i ≤ F.degreeOf i.succ := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have hc : F.coeff (a.cons j) ≠ 0 := by
    rw [← finSuccEquiv_coeff_coeff]
    exact mem_support_iff.mp ha
  simpa only [Finsupp.cons_succ] using
    le_degreeOf_of_mem_support i.succ (mem_support_iff.mpr hc)

/-- The finite array of polynomial coefficients in the retained variable
has coefficient heights bounded by the joint affine height of the
multivariate multiplier. -/
theorem logHeight₁_coeff_finSuccEquiv_le {k : Type*} [Field k] [NumberField k] {r : ℕ}
    (F : MvPolynomial (Fin (r+1)) k) (j : ℕ) (a : Fin r →₀ ℕ) :
    Height.logHeight₁ (((finSuccEquiv k r F).coeff j).coeff a) ≤
      Height.logHeightAff (fun u : F.support ↦ F.coeff u.val) := by
  rw [finSuccEquiv_coeff_coeff]
  by_cases h : F.coeff (a.cons j) = 0
  · rw [h, Height.logHeight₁_zero]
    exact Height.logHeightAff_nonneg _
  · exact Height.logHeight₁_le_logHeightAff _ (⟨a.cons j, mem_support_iff.mpr h⟩ : F.support)

end GonalityDensity

#print axioms GonalityDensity.totalDegree_le_sum_degreeCaps
#print axioms GonalityDensity.degreeOf_coeff_finSuccEquiv_le
#print axioms GonalityDensity.logHeight₁_coeff_finSuccEquiv_le
