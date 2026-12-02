import DensityMordellLangPolynomialLength
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-place bound for an implicit formal expansion

In a nonarchimedean absolute value, the coefficients of an implicit
power series are controlled by a power of the ratio between the
coefficient bound and the nonzero linear term. Convolution accounts
for the exponent 2 times the degree minus one.
-/

open Finset Finsupp

namespace GonalityDensity

noncomputable section

variable {F σ ι : Type*} [Field F]

/-- A common bound for the summands bounds the entire sum at a finite place. -/
theorem abv_nonarchimedean_sum_le_const (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ C := by
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hle⟩ := hv.finset_image_add_of_nonempty (g := f) hs
    exact hle.trans (h i hi)
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using hC

private theorem implicitConvolution_exponent [DecidableEq σ] {d a : σ →₀ ℕ} {b : ℕ}
    (hd : d ≠ 0) (ha : a ≤ d) (hDistinct : a ≠ 0 ∨ b ≠ 1)
    {l : ℕ →₀ (σ →₀ ℕ)} (hl : l ∈ finsuppAntidiag (range b) (d - a))
    (hNZ : ∀ j ∈ range b, l j ≠ 0) :
    (∀ j ∈ range b, (l j).degree < d.degree) ∧
      (∑ j ∈ range b, (2 * (l j).degree - 1)) ≤ 2 * d.degree - 2 := by
  classical
  have hd₀ : 0 < d.degree := Nat.pos_of_ne_zero ((degree_eq_zero_iff d).not.mpr hd)
  have hdSub : (d - a).degree + a.degree = d.degree := by
    rw [← map_add, tsub_add_cancel_of_le ha]
  have hSum : (∑ j ∈ range b, (l j).degree) = (d - a).degree := by
    rw [← map_sum, (mem_finsuppAntidiag.mp hl).1]
  have hPos (j : ℕ) (hj : j ∈ range b) : 1 ≤ (l j).degree :=
    Nat.pos_of_ne_zero ((degree_eq_zero_iff (l j)).not.mpr (hNZ j hj))
  have hExp : (∑ j ∈ range b, (2 * (l j).degree - 1)) + b = 2 * (d - a).degree := by
    calc
      _ = ∑ j ∈ range b, ((2 * (l j).degree - 1) + 1) := by
        rw [sum_add_distrib]; simp
      _ = 2 * (∑ j ∈ range b, (l j).degree) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun j hj => by have := hPos j hj; omega
      _ = _ := by rw [hSum]
  have hAorB : 0 < a.degree ∨ b ≠ 1 := hDistinct.imp
    (fun h => Nat.pos_of_ne_zero ((degree_eq_zero_iff a).not.mpr h)) id
  constructor
  · intro j hj
    rcases hAorB with hA | hB
    · have hJ : (l j).degree ≤ (d - a).degree := by
        rw [← hSum]
        exact single_le_sum (f := fun i => (l i).degree) (fun _ _ => Nat.zero_le _) hj
      omega
    · have hB₂ : 2 ≤ b := by have := mem_range.mp hj; omega
      have hRest : ((range b).erase j).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem hj, card_range]
        omega
      obtain ⟨i, hi⟩ := hRest
      have hTail : 1 ≤ ∑ i ∈ (range b).erase j, (l i).degree :=
        (hPos i (mem_of_mem_erase hi)).trans
          (single_le_sum (f := fun i => (l i).degree) (fun _ _ => Nat.zero_le _) hi)
      have hJ := sum_erase_add (range b) (fun j => (l j).degree) hj
      omega
  · rcases hAorB with hA | hB
    · omega
    · rcases b with _ | b
      · simp
      · omega

/-- Ultrametric coefficient bound for a multivariate implicit equation.
The summation contains only the terms other than the linear term in the
dependent variable, which is separated explicitly. -/
theorem abv_coeff_implicitPowerSeries_le (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (f : MvPowerSeries σ F) (hZero : MvPowerSeries.coeff 0 f = 0)
    (r : F) (hr : r ≠ 0) (B : ℝ) (hB : v r ≤ B)
    (S : Finset ι) (a : ι → σ →₀ ℕ) (b : ι → ℕ) (c : ι → F)
    (hOther : ∀ i ∈ S, a i ≠ 0 ∨ b i ≠ 1) (hCoeff : ∀ i ∈ S, v (c i) ≤ B)
    (hEq : MvPowerSeries.C r * f +
      (∑ i ∈ S, MvPowerSeries.monomial (a i) (c i) * f ^ b i) = 0)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    v (MvPowerSeries.coeff d f) ≤ (B / v r) ^ (2 * d.degree - 1) := by
  classical
  let ρ := B / v r
  have hr₀ : 0 < v r := v.pos hr
  have hB₀ : 0 ≤ B := hr₀.le.trans hB
  have hρ : 1 ≤ ρ := (le_div_iff₀ hr₀).2 (by simpa using hB)
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  change v (MvPowerSeries.coeff d f) ≤ ρ ^ (2 * d.degree - 1)
  revert hd
  induction d using (InvImage.wf (fun d : σ →₀ ℕ => d.degree) wellFounded_lt).induction with
  | h d hInd =>
    intro hd
    let M := ρ ^ (2 * d.degree - 2)
    have hM : 0 ≤ M := pow_nonneg hρ₀ _
    have hBound (i : ι) (hi : i ∈ S) : v (MvPowerSeries.coeff d
        (MvPowerSeries.monomial (a i) (c i) * f ^ b i)) ≤ B * M := by
      rw [MvPowerSeries.coeff_monomial_mul]
      by_cases hA : a i ≤ d
      · rw [ite_eq_left hA, map_mul]
        have hPower : v (MvPowerSeries.coeff (d - a i) (f ^ b i)) ≤ M := by
          rw [MvPowerSeries.coeff_pow]
          apply abv_nonarchimedean_sum_le_const v hv _ _ hM
          intro l hl
          by_cases hL : ∃ j ∈ range (b i), l j = 0
          · obtain ⟨j, hj, hj₀⟩ := hL
            rw [prod_eq_zero hj (hj₀ ▸ hZero), map_zero]
            exact hM
          · push Not at hL
            obtain ⟨hStrict, hExponent⟩ := implicitConvolution_exponent hd hA (hOther i hi) hl hL
            rw [map_prod]
            refine (prod_le_prod₀ (g := fun j => ρ ^ (2 * (l j).degree - 1))
              (fun _ _ => v.nonneg _) (fun j hj => ?_)).trans ?_
            · exact hInd (l j) (hStrict j hj) (hL j hj)
            · rw [prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ hρ hExponent
        exact mul_le_mul (hCoeff i hi) hPower (v.nonneg _) hB₀
      · rw [ite_eq_right hA, map_zero]
        exact mul_nonneg hB₀ hM
    have hApply := congrArg (MvPowerSeries.coeff d) hEq
    simp only [map_add, map_sum, MvPowerSeries.coeff_C_mul, map_zero] at hApply
    have hMain : v r * v (MvPowerSeries.coeff d f) ≤ B * M := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left hApply, map_neg_eq_map]
      exact abv_nonarchimedean_sum_le_const v hv _ _ (mul_nonneg hB₀ hM) hBound
    have hd₀ : 0 < d.degree := Nat.pos_of_ne_zero ((degree_eq_zero_iff d).not.mpr hd)
    have hρr : v r * ρ = B := by rw [mul_comm, div_mul_cancel₀ _ hr₀.ne']
    have hFactor : B * M = v r * ρ ^ (2 * d.degree - 1) := by
      change B * ρ ^ (2 * d.degree - 2) = _
      rw [show 2 * d.degree - 1 = (2 * d.degree - 2) + 1 by omega,
        pow_succ, ← hρr]
      ring
    rw [hFactor] at hMain
    exact le_of_mul_le_mul_left hMain hr₀

end
end GonalityDensity

#print axioms GonalityDensity.abv_coeff_implicitPowerSeries_le
