import DensityMordellLangTerminalAffinePoint
import DensityMordellLangDegreeParameterCuts
import DensityMordellLangProjectiveHeightSelectedRows
import DensityMordellLangSelectedChartPointHeight

/-! # Isolated-point height from any finite list of affine cutting equations -/

namespace GonalityDensity

open MvPolynomial Finset Height

set_option maxHeartbeats 1300000 in
/-- Bounded integer linear combinations of separately normalized equations
have bounded height uniformly in their coefficients and supports. -/
theorem exists_height_bound_for_parameter_combinations {k ι σ : Type*}
    [Field k] [NumberField k] [Fintype ι] [Fintype σ] (D N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : ι → MvPolynomial σ k), (∀ j, (f j).totalDegree ≤ D) →
      ∃ (g : ι → MvPolynomial σ k), Ideal.span (Set.range g) = Ideal.span (Set.range f) ∧
        (∀ j, (g j).totalDegree ≤ D) ∧ ∀ c : ι → ℕ, (∑ j, c j) ≤ N →
        let G := ∑ j, c j • g j
        G.totalDegree ≤ D ∧ G.logHeight ≤ B * (1 + ∑ j, (f j).logHeight) := by
  classical
  let S := 2 ^ (Fintype.card σ * D)
  let A : ℝ := ((totalWeight k : ℝ)*Real.log ((Fintype.card ι : ℝ)+1) +
    (Fintype.card ι : ℝ)*(totalWeight k * Real.log (N+1)))
  have hA : 0 ≤ A := by
    have h1 : 0 ≤ Real.log ((Fintype.card ι : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), Nat.cast_nonneg (α := ℝ) N])
    have h2 : 0 ≤ Real.log ((N : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), Nat.cast_nonneg (α := ℝ) N])
    dsimp only [A]; positivity
  refine ⟨S*(A+1),by positivity,?_⟩
  intro f hf
  have he (j : ι) : ∃ c : k, c ≠ 0 ∧ Height.logHeightAff
      (fun a : (c • f j).support ↦ (c • f j).coeff a.val) ≤ (f j).logHeight := by
    by_cases hz : f j = 0
    · refine ⟨1,one_ne_zero,?_⟩
      rw [hz,smul_zero,MvPolynomial.logHeight_zero]
      exact (Height.logHeightAff_zero (ι := (0 : MvPolynomial σ k).support)).le
    · obtain ⟨c,hc,_,HH⟩ := exists_scalar_normalized_polynomial_coefficients (f j) hz
      refine ⟨c,hc,?_⟩
      rw [show c • f j = MvPolynomial.C c * f j from smul_eq_C_mul _ _]
      exact HH.le
  choose v hv huv using he
  let g (j : ι) := v j • f j
  have hgd j : (g j).totalDegree ≤ D := (totalDegree_smul_le _ _).trans (hf j)
  refine ⟨g,ideal_span_range_smul_polynomials f v hv,hgd,?_⟩
  intro c hc G
  have hD : G.totalDegree ≤ D := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le (fun j _ ↦ (totalDegree_smul_le (c j) (g j)).trans (hgd j)))
  have hS : G.support.card ≤ S := (card_support_le_two_pow G).trans (Nat.pow_le_pow_right (by decide)
    ((sum_le_sum (s := (univ : Finset σ)) (g := fun _ ↦ D)
      (fun j _ ↦ (degreeOf_le_totalDegree G j).trans hD)).trans_eq (by simp)))
  let H := ∑ j, (f j).logHeight
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ ↦ MvPolynomial.logHeight_nonneg _
  have hcoef (j : ι) (m : σ →₀ ℕ) : Height.logHeight₁ ((g j).coeff m) ≤ (f j).logHeight := by
    by_cases hz : (g j).coeff m = 0
    · rw [hz,logHeight₁_zero]; exact MvPolynomial.logHeight_nonneg _
    · exact (logHeight₁_le_logHeightAff _ (⟨m,mem_support_iff.mpr hz⟩ : (g j).support)).trans (huv j)
  have hc' (j : ι) : Height.logHeight₁ (c j : k) ≤ totalWeight k * Real.log (N+1) := by
    have h := logHeightAff_nat_row_le (k := k) (fun _ : Unit ↦ c j) N
      (fun _ ↦ (single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans hc)
    simpa only [Height.logHeightAff_unique,Fintype.card_unique,Nat.cast_one,one_mul] using h
  have hg (m) : logHeight₁ (G.coeff m) ≤ A+H := by
    have hcG : G.coeff m = ∑ j, (c j : k)*(g j).coeff m := by
      simp only [G,coeff_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Nat.cast_smul_eq_nsmul k,smul_eq_C_mul,coeff_C_mul]
    rw [hcG]
    refine (Height.logHeight₁_sum_le univ _).trans ?_
    have hbound := Finset.sum_le_sum (s := (univ : Finset ι)) (fun j _ ↦
      (logHeight₁_mul_le (c j : k) ((g j).coeff m)).trans (add_le_add (hc' j) (hcoef j m)))
    rw [sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hbound
    have hlog : Real.log (Fintype.card ι : ℝ) ≤ Real.log ((Fintype.card ι : ℝ)+1) := by
      by_cases h0 : Fintype.card ι = 0
      · simp [h0]
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by linarith)
    dsimp only [A,H]
    simpa only [card_univ] using (add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
      hbound).trans_eq (by ring)
  refine ⟨hD,?_⟩
  have hh : G.logHeight ≤ ∑ j : G.support, logHeight₁ (G.coeff j.val) := by
    rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_support,
      ← Height.logHeight_eq_log_mulHeight]
    exact (logHeight_le_logHeightAff _).trans (logHeightAff_le_sum_logHeight₁ _)
  have hsum := Finset.sum_le_sum (s := (univ : Finset G.support)) (g := fun _ ↦ A+H)
    (fun j _ ↦ hg j.val)
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hsum
  refine (hh.trans hsum).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hS : (G.support.card:ℝ) ≤ S)
    (add_nonneg hA hH)).trans ?_)
  change (S:ℝ)*(A+H) ≤ ((S:ℝ)*(A+1))*(1+H)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hA hH]) (Nat.cast_nonneg S)

/-- The number of given equations can exceed the ambient dimension. Choosing
bounded parameter combinations preserves the selected minimal prime and
controls the height of each coordinate by the projective heights of the
original equations. -/
theorem exists_height_bound_for_isolated_affine_point_many_equations
    (k ι : Type*) [Field k] [NumberField k] [Fintype ι] (s D : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : ι → MvPolynomial (Fin s) k,
      (∀ j, (f j).totalDegree ≤ D) → ∀ y : Fin s → k,
      coordinateEvaluationPrime (k := k) y ∈ (Ideal.span (Set.range f)).minimalPrimes →
      ∀ i, logHeight₁ (y i) ≤ B*(1 + ∑ j, (f j).logHeight) := by
  classical
  let N := degreeComponentBudget s D
  obtain ⟨C,hC,hc⟩ := exists_height_bound_for_parameter_combinations
    (k := k) (ι := ι) (σ := Fin s) D N
  obtain ⟨A,hA,hpoint⟩ := exists_height_bound_for_isolated_affine_point k s D
  refine ⟨A*(C+1),by positivity,?_⟩
  intro f hf y hy i
  obtain ⟨g,hg,hgd,hG⟩ := hc f hf
  let p := coordinateEvaluationPrime (k := k) y
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective (MvPolynomial.aeval (R := k) y)
    (fun z ↦ ⟨MvPolynomial.C z,by simp⟩)
  have hp : p.height.toNat = s := by simp [MvPolynomial.height_eq_natCard_of_isMaximal p]
  obtain ⟨c,hN,hmin⟩ := exists_degree_bounded_parameter_cuts_at_minimalPrime g p (hg.symm ▸ hy) D hgd
  rw [hp] at hmin hN
  let G (j : Fin s) := ∑ t, c j.val t • g t
  have hb (j : Fin s) := hG (c j.val) (by simpa [N] using hN j.val j.isLt)
  have hI : Ideal.span (Set.range G) = parameterCutIdeal g c s := by
    apply congrArg Ideal.span
    ext z
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j.val,j.isLt,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩
  let H := ∑ j, (f j).logHeight
  have hh := hpoint G (C*(1+H)) (fun j ↦ (hb j).1) (fun j ↦ (hb j).2) y (hI.symm ▸ hmin) i
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ MvPolynomial.logHeight_nonneg _
  exact hh.trans (by change A*(C*(1+H)+1) ≤ A*(C+1)*(1+H); nlinarith only [mul_nonneg hA hH])

end GonalityDensity

#print axioms GonalityDensity.exists_height_bound_for_isolated_affine_point_many_equations
