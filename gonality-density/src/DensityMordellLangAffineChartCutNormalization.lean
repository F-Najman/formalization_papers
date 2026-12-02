import DensityMordellLangProjectiveHeightSelectedRows
import DensityMordellLangSelectedGenericImplicit

/-! # Normalizing the actual dehomogenized chart cuts -/

namespace GonalityDensity

open MvPolynomial Finset Height

/-- Normalize the individual affine cuts without changing their degree caps,
projection centre or vanishing on the selected chart. Their joint affine
coefficient height is bounded by the original projective coefficient heights. -/
theorem exists_normalized_affine_chart_cuts
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype ι] {n : ℕ}
    (F : ι → MvPolynomial (σ ⊕ Fin n) k) (d : ι → ℕ)
    (S : ℕ) (hS : ∀ i, (F i).support.card ≤ S) :
    ∃ c : ι → k, (∀ i, c i ≠ 0) ∧
      let P (i : ι) := c i • F i
      (∀ i, (P i).totalDegree ≤ (F i).totalDegree) ∧
      (∀ i, (P i).support = (F i).support) ∧
      Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (homogeneousComponent (d i) (P i)))) =
        Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (homogeneousComponent (d i) (F i)))) ∧
      logHeightAff (fun u : Σ i : ι, (P i).support ↦ (P u.1).coeff u.2.val) ≤
        (S : ℝ) * ∑ i, (F i).logHeight := by
  classical
  have he (i : ι) : ∃ c : k, c ≠ 0 ∧
      ∀ a, Height.logHeight₁ ((c • F i).coeff a) ≤ (F i).logHeight := by
    by_cases hz : F i = 0
    · exact ⟨1,one_ne_zero,fun a => by simp [hz]⟩
    · obtain ⟨p,hp⟩ := MvPolynomial.support_nonempty.mpr hz
      have hp₀ := MvPolynomial.mem_support_iff.mp hp
      refine ⟨((F i).coeff p)⁻¹, inv_ne_zero hp₀, fun a => ?_⟩
      rw [smul_eq_C_mul, coeff_C_mul, mul_comm, ← div_eq_mul_inv]
      exact logHeight₁_coeff_div_le_projective (F i) p hp₀ a
  choose c hc hCoeff using he
  refine ⟨c,hc,?_⟩
  intro P
  have hSupp (i : ι) : (P i).support = (F i).support := by
    apply Finset.ext
    intro m
    simp [MvPolynomial.mem_support_iff, P, smul_eq_C_mul, coeff_C_mul, hc]
  have hCenter (i : ι) : homogeneousProjectionCenterCut (homogeneousComponent (d i) (P i)) =
      c i • homogeneousProjectionCenterCut (homogeneousComponent (d i) (F i)) := by
    simp [P, smul_eq_C_mul, homogeneousProjectionCenterCut, sumAlgEquiv_C_inl]
  refine ⟨fun i => totalDegree_smul_le _ _, hSupp, ?_, ?_⟩
  · simp only [hCenter, ideal_span_range_smul_polynomials _ _ hc]
  · refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
    rw [Fintype.sum_sigma, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ ∑ _ : (P i).support, (F i).logHeight :=
        Finset.sum_le_sum (fun a _ => hCoeff i a.val)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, hSupp]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS i) (MvPolynomial.logHeight_nonneg _)

#print axioms exists_normalized_affine_chart_cuts

end GonalityDensity
