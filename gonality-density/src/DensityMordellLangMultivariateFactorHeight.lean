import DensityMordellLangSliceNormForm
import Mathlib.Analysis.Polynomial.Fourier
import TauCeti.Analysis.Polynomial.SupNorm.Factor

/-! # Coefficient heights of factors with a partial-degree error -/

namespace GonalityDensity

open MvPolynomial Finset NumberField
open scoped Polynomial Nat

private theorem supNorm_le_of_circle_bound (p : ℂ[X]) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) : p.supNorm ≤ B := by
  rw [Polynomial.supNorm_eq_iSup]
  apply Real.iSup_le _ hB
  intro i
  by_cases hi : i ∈ p.support
  · have hs : ‖p.coeff i‖ ^ 2 ≤ ∑ j ∈ p.support, ‖p.coeff j‖ ^ 2 :=
      single_le_sum (fun j _ ↦ sq_nonneg ‖p.coeff j‖) hi
    rw [p.sum_sq_norm_coeff_eq_circleAverage] at hs
    have hc : Real.circleAverage (fun z : ℂ ↦ ‖p.eval z‖ ^ 2) 0 1 ≤ B ^ 2 := by
      apply Real.circleAverage_mono_on_of_le_circle ((show Continuous (fun z : ℂ ↦ ‖p.eval z‖ ^ 2) by fun_prop).continuousOn.circleIntegrable')
      intro z hz
      exact pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa using hz)) _
    nlinarith [hs.trans hc, norm_nonneg (p.coeff i)]
  · simpa [Polynomial.notMem_support_iff.mp hi] using hB

/-- Successively fix one coefficient in each factor. At each step the
one-variable Gelfond inequality costs only the degrees in that variable. -/
private theorem prod_coeff_le_of_torus_bound {ι : Type*} [Fintype ι] {n : ℕ}
    (f : ι → MvPolynomial (Fin n) ℂ) (a : ι → Fin n →₀ ℕ) (d : ι → Fin n → ℕ)
    (hd : ∀ i j, (f i).degreeOf j ≤ d i j) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) → ‖MvPolynomial.eval x (∏ i, f i)‖ ≤ B) :
    ∏ i, ‖(f i).coeff (a i)‖ ≤ (2 : ℝ) ^ (∑ j, ∑ i, d i j) * B := by
  classical
  induction n generalizing B with
  | zero =>
    have hh := h 0 (fun j ↦ Fin.elim0 j)
    have hzero (i : ι) : a i = 0 := Subsingleton.elim _ _
    rw [MvPolynomial.eval_zero, map_prod, norm_prod] at hh
    simpa [hzero, constantCoeff_eq] using hh
  | succ n ih =>
    let F (i : ι) := finSuccEquiv ℂ n (f i)
    let g (i : ι) := (F i).coeff (a i 0)
    have hg (i j) : (g i).degreeOf j ≤ d i j.succ :=
      (degreeOf_coeff_finSuccEquiv (f i) j (a i 0)).trans (hd i j.succ)
    have hslice (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ = 1) :
        ‖eval x (∏ i, g i)‖ ≤ (2 : ℝ) ^ (∑ i, d i 0) * B := by
      let q (i : ι) := (F i).map (eval x)
      have hcircle (z : ℂ) (hz : ‖z‖ = 1) : ‖(∏ i, q i).eval z‖ ≤ B := by
        have hunit (j : Fin (n+1)) : ‖Fin.cons (α := fun _ ↦ ℂ) z x j‖ = 1 := by
          cases j using Fin.cases with
          | zero => exact hz
          | succ t => exact hx t
        have hh := h (Fin.cons (α := fun _ ↦ ℂ) z x) hunit
        simpa only [map_prod, eval_eq_eval_mv_eval', q, F, Polynomial.eval_prod] using hh
      have hq : (∏ i, q i).natDegree ≤ ∑ i, d i 0 := by
        apply (Polynomial.natDegree_prod_le _ _).trans
        exact sum_le_sum (fun i _ ↦ ((Polynomial.natDegree_map_le).trans
          (by simpa only [F, natDegree_finSuccEquiv] using hd i 0)))
      rw [map_prod, norm_prod]
      calc
        _ ≤ ∏ i, (q i).supNorm := by
          apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          intro i _
          simpa only [q, Polynomial.coeff_map, g] using (q i).le_supNorm (a i 0)
        _ ≤ _ := (Polynomial.prod_supNorm_le_two_pow_mul_supNorm_prod univ q).trans
          (mul_le_mul (pow_le_pow_right₀ (by norm_num) hq) (supNorm_le_of_circle_bound _ hB hcircle)
            (Polynomial.supNorm_nonneg _) (by positivity))
    have hh := ih g (fun i ↦ (a i).tail) (fun i j ↦ d i j.succ) hg (by positivity) hslice
    simpa only [g, F, finSuccEquiv_coeff_coeff, Finsupp.cons_tail, Fin.sum_univ_succ, pow_add,
      mul_assoc, mul_left_comm, mul_comm] using hh

/-- Coefficientwise Gelfond estimate on the complex polydisc. Its
exponential factor uses the sum of the partial degrees. -/
theorem multivariate_prod_coeff_le {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial (Fin n) ℂ) (hf : ∀ i, f i ≠ 0) (a : ι → Fin n →₀ ℕ) :
    let D := ∏ i, f i
    ∏ i, ‖(f i).coeff (a i)‖ ≤ (2 : ℝ) ^ (∑ j, D.degreeOf j) *
      ∑ m ∈ D.support, ‖D.coeff m‖ := by
  classical
  intro D
  have hd (j : Fin n) : D.degreeOf j = ∑ i, (f i).degreeOf j :=
    degreeOf_prod_eq _ _ (fun i _ ↦ hf i)
  simp_rw [hd]
  apply prod_coeff_le_of_torus_bound f a _ (fun _ _ ↦ le_rfl) (sum_nonneg (fun _ _ ↦ norm_nonneg _))
  intro x hx
  rw [MvPolynomial.eval_eq']
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m _
  simp [norm_prod, norm_pow, hx, D]

private theorem support_card_le_two_pow_sum {n : ℕ} {k : Type*} [Field k]
    (D : MvPolynomial (Fin n) k) : D.support.card ≤ 2 ^ (∑ j, D.degreeOf j) := by
  classical
  let d := fun j ↦ D.degreeOf j
  have hs : D.support ⊆ univ.image (boxMonomial d) := by
    intro m hm
    obtain ⟨i, hi⟩ := exists_boxMonomial_eq_of_mem_support (fun j ↦ le_refl (D.degreeOf j)) hm
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  calc
    _ ≤ _ := (card_le_card hs).trans card_image_le
    _ = ∏ j, (d j + 1) := by simp
    _ ≤ ∏ j, 2 ^ d j := Finset.prod_le_prod (fun j _ ↦ Nat.lt_two_pow_self (n := d j))
    _ = _ := by rw [prod_pow_eq_pow_sum]

/-- Combine a common archimedean loss for a family of coefficient norms
with exact nonarchimedean Gauss multiplicativity. -/
private theorem polynomial_height_product_of_local_bound {k ι : Type*} [Field k] [NumberField k]
    [Fintype ι] (f : ι → k[X]) (hf : ∀ i, f i ≠ 0) {b : ℕ}
    (harch : ∀ v : InfinitePlace k, ∏ i, (f i).gaussNorm v.val 1 ≤
      2 ^ b * (∏ i, f i).gaussNorm v.val 1) :
    ∑ i, (f i).logHeight ≤ (∏ i, f i).logHeight + Module.finrank ℚ k * b * Real.log 2 := by
  classical
  have hprod : ∏ i, f i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ ↦ hf i)
  have hfinite (v : FinitePlace k) : (∏ i, f i).gaussNorm v.val 1 = ∏ i, (f i).gaussNorm v.val 1 := by
    let := Polynomial.gaussNorm_isAbsoluteValue (v := v.val) v.add_le (by norm_num : (0 : ℝ) < 1)
    exact map_prod (IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm v.val 1)) f univ
  have hmul : ∏ i, (f i).mulHeight ≤ 2 ^ (Module.finrank ℚ k * b) * (∏ i, f i).mulHeight := by
    rw [Polynomial.mulHeight_eq_of_numberField hprod]
    simp_rw [prod_congr rfl (fun i (_ : i ∈ univ) ↦ Polynomial.mulHeight_eq_of_numberField (hf i))]
    rw [prod_mul_distrib, prod_finprod_comm univ _ (fun i _ ↦ Polynomial.hasFiniteMulSupport_gaussNorm (hf i))]
    simp_rw [← hfinite]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (finprod_nonneg (fun _ ↦ Polynomial.gaussNorm_nonneg _ _ (by positivity)))
    rw [prod_comm]
    simp_rw [prod_pow]
    calc
      _ ≤ ∏ v : InfinitePlace k, (2 ^ b * (∏ i, f i).gaussNorm v.val 1) ^ v.mult := by
        apply prod_le_prod₀ (fun v _ ↦ pow_nonneg (prod_nonneg (fun _ _ ↦ Polynomial.gaussNorm_nonneg _ _ (by positivity))) _)
        exact fun v _ ↦ pow_le_pow_left₀ (prod_nonneg (fun _ _ ↦ Polynomial.gaussNorm_nonneg _ _ (by positivity))) (harch v) _
      _ = _ := by
        simp_rw [mul_pow, ← pow_mul]
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, InfinitePlace.sum_mult_eq, Nat.mul_comm]
  have h := Real.log_le_log (prod_pos (fun i _ ↦ Polynomial.mulHeight_pos (f i))) hmul
  rw [Real.log_prod (fun i _ ↦ (Polynomial.mulHeight_pos (f i)).ne'),
    Real.log_mul (by positivity) (Polynomial.mulHeight_pos _).ne', Real.log_pow] at h
  simpa only [← Polynomial.logHeight_eq_log_mulHeight, Nat.cast_mul, add_comm] using h

/-- Global bound over a number field for the sum of factor heights.
The error is linear in the sum of partial degrees of the product. -/
theorem sum_logHeight_factors_le_partial_degrees {k ι : Type*} [Field k] [NumberField k]
    [Fintype ι] {n : ℕ} (f : ι → MvPolynomial (Fin n) k) (hf : ∀ i, f i ≠ 0) :
    let D := ∏ i, f i
    ∑ i, (f i).logHeight ≤ D.logHeight +
      Module.finrank ℚ k * (2 * ∑ j, D.degreeOf j : ℕ) * Real.log 2 := by
  classical
  intro D
  let d := fun j ↦ D.degreeOf j
  have hdeg (j : Fin n) : d j = ∑ i, (f i).degreeOf j := degreeOf_prod_eq _ _ (fun i _ ↦ hf i)
  have hd (i : ι) (j : Fin n) : (f i).degreeOf j ≤ d j := by
    rw [hdeg]
    exact single_le_sum (fun t _ ↦ Nat.zero_le ((f t).degreeOf j)) (mem_univ i)
  obtain ⟨E, hE⟩ := exists_coefficientEncoding_of_box (k := k) d
  let g (i : ι) := E (f i)
  have hg (i : ι) := (hE (f i) (hd i)).2.1 (hf i)
  have hprod : ∏ i, g i = E D := (map_prod E f univ).symm
  have hED := hE D (fun _ ↦ le_rfl)
  have ha (v : InfinitePlace k) : ∏ i, (g i).gaussNorm v.val 1 ≤
      2 ^ (2 * ∑ j, d j) * (∏ i, g i).gaussNorm v.val 1 := by
    have hex (i : ι) : ∃ a, v ((f i).coeff a) = ⨆ m, v ((f i).coeff m) := by
      let F := fun m ↦ v ((f i).coeff m)
      have hr : (Set.range F).Finite := by
        simpa only [F, Set.range_comp'] using ((AddMonoidAlgebra.coeff (f i)).finite_range.image v)
      obtain ⟨_, hm⟩ := hr.isCompact.exists_isGreatest (Set.range_nonempty F)
      obtain ⟨a, ha⟩ := hm.1
      exact ⟨a, ha.trans hm.csSup_eq.symm⟩
    choose a ha using hex
    let emb := v.embedding
    have hb (i : ι) : MvPolynomial.map emb (f i) ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective emb emb.injective)).mpr (hf i)
    have h := multivariate_prod_coeff_le (fun i ↦ MvPolynomial.map emb (f i)) hb a
    have hdemb (j : Fin n) : (MvPolynomial.map emb D).degreeOf j = d j := by
      simp [d, MvPolynomial.degreeOf, degrees_map_of_injective D emb.injective]
    simp only [← map_prod, show ∏ i, f i = D from rfl, hdemb, coeff_map, emb, InfinitePlace.norm_embedding_eq,
      support_map_of_injective D v.embedding.injective] at h
    have hc (i : ι) : (g i).gaussNorm v.val 1 = v ((f i).coeff (a i)) :=
      ((hE (f i) (hd i)).2.2 v.val).trans (ha i).symm
    rw [hprod, hED.2.2 v.val]
    simp_rw [hc]
    rw [map_prod] at h
    apply h.trans
    have hr : BddAbove (Set.range (fun a ↦ v (D.coeff a))) := by
      simpa only [Set.range_comp'] using ((AddMonoidAlgebra.coeff D).finite_range.image v).bddAbove
    have hs : ∑ m ∈ D.support, v (D.coeff m) ≤ (D.support.card : ℝ) * (⨆ m, v (D.coeff m)) := by
      simpa using sum_le_sum (s := D.support) (fun m _ ↦ le_ciSup hr m)
    have hn : (D.support.card : ℝ) ≤ 2 ^ (∑ j, d j) := by exact_mod_cast support_card_le_two_pow_sum D
    rw [two_mul, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hn (Real.iSup_nonneg (fun _ ↦ v.val.nonneg _)))) (by positivity)
  have h := polynomial_height_product_of_local_bound g hg ha
  rw [hprod, hED.1] at h
  simpa only [g, fun i ↦ (hE (f i) (hd i)).1, d] using h

/-- Extraction of a factor with its full multiplicity pays a single
linear partial-degree error for the whole polynomial. -/
theorem factor_height_with_multiplicity_le_partial_degrees {k : Type*} [Field k] [NumberField k]
    {n : ℕ} (F H : MvPolynomial (Fin n) k) {e : ℕ} (hF : F ≠ 0) (hH : H ≠ 0) (hd : F ^ e ∣ H) :
    e * F.logHeight ≤ H.logHeight + Module.finrank ℚ k * (2 * ∑ j, H.degreeOf j : ℕ) * Real.log 2 := by
  classical
  obtain ⟨G, hG⟩ := hd
  have hnG : G ≠ 0 := fun h ↦ hH (by rw [hG, h, mul_zero])
  let f : Option (Fin e) → MvPolynomial (Fin n) k := fun i ↦ i.elim G (fun _ ↦ F)
  have hn (i) : f i ≠ 0 := by cases i <;> assumption
  have hp : ∏ i, f i = H := by rw [Fintype.prod_option]; simp [f, hG, mul_comm]
  have hh := sum_logHeight_factors_le_partial_degrees f hn
  rw [hp, Fintype.sum_option] at hh
  simp only [f, Option.elim_none, Option.elim_some, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  linarith [G.logHeight_nonneg]

end GonalityDensity

#print axioms GonalityDensity.multivariate_prod_coeff_le

#print axioms GonalityDensity.factor_height_with_multiplicity_le_partial_degrees
