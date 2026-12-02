import DensityMordellLangHomogeneousSeparatorPencilHeight
import DensityMordellLangHomogeneousSeparatorFromPullback
import DensityMordellLangAffineChartCutNormalization

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Boundedly many homogeneous components can be separated by a homogeneous
polynomial in the very same projection coordinates, with controlled height. -/
theorem exists_uniform_bounded_homogeneous_separator_before_pullback
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
    (D B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J : Type} [Fintype J], Fintype.card J ≤ B →
      ∀ (M : ι → σ → k) (P : MvPolynomial ι k), P ≠ 0 → P.totalDegree ≤ D →
      ∀ (j : ι) (p : Ideal (MvPolynomial σ k)),
        p.IsHomogeneous (homogeneousSubmodule σ k) → projectionPullback M P ∈ p →
      ∀ (q : J → Ideal (MvPolynomial σ k)) [∀ t, (q t).IsPrime],
        (∀ t, projectionPullback M P ∉ q t) → (∀ t, projectionLinearForm M j ∉ q t) →
      ∃ F : MvPolynomial ι k, F.IsHomogeneous D ∧ projectionPullback M F ∈ p ∧
        (∀ t, projectionPullback M F ∉ q t) ∧ F.logHeight ≤ C * (1 + P.logHeight) := by
  classical
  obtain ⟨C₀,C₁,h₀,h₁,h⟩ := exists_uniform_height_of_separator_pencil (k := k) (σ := ι) D
  let L : Type _ := (Unit ⊕ Unit ⊕ Fin (D+1)) × criticalLowMonomials ι (D+1)
  let H := totalWeight k * Real.log (max 1 (B : ℝ))
  have hH : 0 ≤ H := by
    unfold H
    exact mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))
  let Budget := C₀ + C₁ * Fintype.card L * (1 + H)
  refine ⟨Budget,by dsimp [Budget]; positivity,?_⟩
  intro J _ hJ M P hP hD j p hp hPp q _ hPq hLq
  obtain ⟨a,ha⟩ := support_nonempty.mpr hP
  let s := (P.coeff a)⁻¹
  have hs : s ≠ 0 := inv_ne_zero (mem_support_iff.mp ha)
  let Q := s • P
  have hQD : Q.totalDegree ≤ D := (totalDegree_smul_le _ _).trans hD
  have hQp : projectionPullback M Q ∈ p := by
    rw [show Q = s • P from rfl, map_smul]
    exact (p.restrictScalars k).smul_mem _ hPp
  have hQq (t : J) : projectionPullback M Q ∉ q t := by
    rw [show Q = s • P from rfl, map_smul]
    intro ht
    apply hPq t
    have H := ((q t).restrictScalars k).smul_mem (s⁻¹) ht
    simpa [smul_smul,hs] using H
  obtain ⟨c,hc,hF,hFp,hFq⟩ :=
    exists_homogeneous_separator_before_pullback M Q D hQD j p hp hQp q hQq hLq
  let F := ∑ i : Fin (D+1), (c i : k) • ((X j)^(D-i.val) * homogeneousComponent i.val Q)
  refine ⟨F,hF,hFp,hFq,?_⟩
  have hX : (X j : MvPolynomial ι k).totalDegree ≤ 1 := (totalDegree_X _).le
  let g : Unit ⊕ Unit ⊕ Fin (D+1) → MvPolynomial ι k :=
    Sum.elim (fun _ ↦ Q) (Sum.elim (fun _ ↦ X j) (fun i ↦ C (c i : k)))
  have hcoeff (b : L) : logHeight₁ ((g b.1).coeff b.2.val) ≤ P.logHeight + H := by
    rcases b with ⟨b,a'⟩
    rcases b with _|b
    · change logHeight₁ (Q.coeff a'.val) ≤ _
      rw [show Q = s • P from rfl,smul_eq_C_mul,coeff_C_mul,mul_comm,
        show s = (P.coeff a)⁻¹ from rfl, ← div_eq_mul_inv]
      exact (logHeight₁_coeff_div_le_projective P a (mem_support_iff.mp ha) a'.val).trans
        (le_add_of_nonneg_right hH)
    · rcases b with _|i
      · change logHeight₁ ((X j : MvPolynomial ι k).coeff a'.val) ≤ _
        rw [coeff_X]
        split <;> simp [MvPolynomial.logHeight_nonneg, hH, add_nonneg]
      · change logHeight₁ ((C (c i : k) : MvPolynomial ι k).coeff a'.val) ≤ _
        rw [coeff_C]
        split
        · rw [NumberField.logHeight₁_natCast, ← NumberField.totalWeight_eq_finrank]
          have hi : c i ≤ B := (single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans (hc.trans hJ)
          have hlog : Real.log (c i : ℝ) ≤ Real.log (max (1 : ℝ) (B : ℝ)) := by
            by_cases hz : c i = 0
            · simpa only [hz,Nat.cast_zero,Real.log_zero] using
                Real.log_nonneg (le_max_left (1 : ℝ) (B : ℝ))
            · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
                ((by exact_mod_cast hi : (c i : ℝ) ≤ B).trans (le_max_right _ _))
          exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
            (le_add_of_nonneg_left (MvPolynomial.logHeight_nonneg _))
        · simpa only [logHeight₁_zero] using add_nonneg (MvPolynomial.logHeight_nonneg P) hH
  have hG : logHeightAff (fun b : L ↦ (g b.1).coeff b.2.val) ≤
      Fintype.card L * (P.logHeight + H) := by
    refine (logHeightAff_le_sum_logHeight₁ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul,card_univ] using Finset.sum_le_sum (fun b (_ : b ∈ univ) ↦ hcoeff b)
  refine (h Q (X j) (fun i ↦ (c i : k)) hQD hX).trans ?_
  change C₀ + C₁ * logHeightAff (fun b : L ↦ (g b.1).coeff b.2.val) ≤ _
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hG h₁) C₀).trans ?_
  have hP₀ : 0 ≤ P.logHeight := MvPolynomial.logHeight_nonneg _
  have hL : (0 : ℝ) ≤ Fintype.card L := by positivity
  dsimp [Budget]
  nlinarith [mul_nonneg h₀ hP₀, mul_nonneg (mul_nonneg h₁ hL) (mul_nonneg hH hP₀),
    mul_nonneg h₁ hL]

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_bounded_homogeneous_separator_before_pullback
