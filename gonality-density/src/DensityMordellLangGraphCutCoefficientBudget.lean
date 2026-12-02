import DensityMordellLangGraphCenter
import DensityMordellLangBlockPolynomialRename

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

/-- Bounded linear graph equations increase the affine coefficient height by
only a uniform constant and a linear multiple of the original coefficient budget. -/
theorem graphCut_coefficient_budget
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Fintype ι] {r : ℕ}
    (F : ι → MvPolynomial σ k) (l : Fin r → MvPolynomial σ k) (d : ι → ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (d i)) (hl : ∀ i, (l i).IsHomogeneous 1)
    (D : ℕ) (hD : ∀ i, d i ≤ D) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFA : ∀ i a, logHeight₁ ((F i).coeff a) ≤ A)
    (hlB : ∀ i a, logHeight₁ ((l i).coeff a) ≤ B) :
    let S : ℕ := 2 ^ (Fintype.card (σ ⊕ Fin r) * max D 1)
    1 ≤ S ∧ (∀ i, (projectionGraphCuts F l i).support.card ≤ S) ∧
      logHeightAff (fun u : Σ i : ι ⊕ Fin r, (projectionGraphCuts F l i).support ↦
        (projectionGraphCuts F l u.1).coeff u.2.val) ≤
          (Fintype.card (ι ⊕ Fin r) * S : ℕ) * (A+B+totalWeight k * Real.log 2) := by
  classical
  intro S
  let G := projectionGraphCuts F l
  let e : σ ↪ σ ⊕ Fin r := ⟨Sum.inl,Sum.inl_injective⟩
  have hg (i : ι ⊕ Fin r) : (G i).totalDegree ≤ max D 1 := by
    refine (projectionGraphCuts_homogeneous F l d hF hl i).totalDegree_le.trans ?_
    cases i with
    | inl i => exact (hD i).trans (le_max_left _ _)
    | inr i => exact le_max_right _ _
  have hs (i : ι ⊕ Fin r) : (G i).support.card ≤ S := by
    refine (card_support_le_two_pow (G i)).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      _ ≤ ∑ _ : σ ⊕ Fin r, max D 1 := Finset.sum_le_sum (fun j _ ↦
        (degreeOf_le_totalDegree _ j).trans (hg i))
      _ = _ := by simp
  have hre (P : MvPolynomial σ k) (C : ℝ) (hC : 0 ≤ C) (hP : ∀ a, logHeight₁ (P.coeff a) ≤ C)
      (a : (σ ⊕ Fin r) →₀ ℕ) : logHeight₁ ((rename e P).coeff a) ≤ C := by
    rcases coeff_rename_from_source e P a with he|⟨b,hb⟩
    · simpa only [he,logHeight₁_zero] using hC
    · exact hb.symm ▸ hP b
  have H (i : ι ⊕ Fin r) (a : (σ ⊕ Fin r) →₀ ℕ) :
      logHeight₁ ((G i).coeff a) ≤ A+B+totalWeight k * Real.log 2 := by
    cases i with
    | inl i =>
      refine (hre (F i) A hA (hFA i) a).trans ?_
      exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
    | inr i =>
      change logHeight₁ ((rename e (l i) - X (Sum.inr i : σ ⊕ Fin r)).coeff a) ≤ _
      have hc : (rename e (l i) - X (Sum.inr i : σ ⊕ Fin r)).coeff a =
          (rename e (l i)).coeff a - (X (Sum.inr i : σ ⊕ Fin r) : MvPolynomial (σ ⊕ Fin r) k).coeff a :=
        map_sub (MvPolynomial.lcoeff k a) _ _
      rw [hc]
      have hX : logHeight₁ ((X (.inr i) : MvPolynomial (σ ⊕ Fin r) k).coeff a) = 0 := by
        rw [coeff_X]
        split <;> simp
      linarith [logHeight₁_sub_le ((rename e (l i)).coeff a) ((X (.inr i) :
        MvPolynomial (σ ⊕ Fin r) k).coeff a), hre (l i) B hB (hlB i) a]
  refine ⟨one_le_pow₀ (by decide),hs,?_⟩
  refine (logHeightAff_le_sum_logHeight₁ _).trans ?_
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i : ι ⊕ Fin r, (S : ℝ) * (A+B+totalWeight k * Real.log 2) := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.sum_le_sum (fun a _ ↦ H i a.val)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (by positivity)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,card_univ,Nat.cast_mul,mul_assoc]

end GonalityDensity

#print axioms GonalityDensity.graphCut_coefficient_budget
