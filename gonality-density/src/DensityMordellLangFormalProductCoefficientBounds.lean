import DensityMordellLangImplicitNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.Basic

/-! # Local Taylor estimates for products of normalized functions -/

open Finset
open Finset.HasAntidiagonal

namespace GonalityDensity

variable {F σ ι : Type*} [Field F]

private theorem abv_coeff_decomposition_prod_profile_le (v : AbsoluteValue F ℝ)
    (s : Finset ι) (f : ι → MvPowerSeries σ F) (A : ι → ℝ) (ρ : (σ →₀ ℕ) →+ Additive ℝ)
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, v (MvPowerSeries.coeff e (f i)) ≤ A i * Additive.toMul (ρ e))
    (d : σ →₀ ℕ) [DecidableEq ι] [DecidableEq σ]
    (l : ι →₀ (σ →₀ ℕ)) (hl : l ∈ finsuppAntidiag s d) :
    v (∏ i ∈ s, MvPowerSeries.coeff (l i) (f i)) ≤ (∏ i ∈ s, A i) * Additive.toMul (ρ d) := by
  rw [map_prod]
  calc
    _ ≤ ∏ i ∈ s, A i * Additive.toMul (ρ (l i)) :=
      Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i hi => hf i hi (l i))
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      congr 1
      change ((∑ i ∈ s, ρ (l i)) : Additive ℝ) = ρ d
      rw [← map_sum, (mem_finsuppAntidiag.mp hl).1]

/-- At every place, the coefficient radius separates from the bounds
on the values of the individual normalized factors. -/
theorem abv_coeff_formal_prod_profile_le (v : AbsoluteValue F ℝ)
    (s : Finset ι) [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPowerSeries σ F) (A : ι → ℝ) (ρ : (σ →₀ ℕ) →+ Additive ℝ)
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, v (MvPowerSeries.coeff e (f i)) ≤ A i * Additive.toMul (ρ e))
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (∏ i ∈ s, f i)) ≤
      ((finsuppAntidiag s d).card : ℝ) * ((∏ i ∈ s, A i) * Additive.toMul (ρ d)) := by
  rw [MvPowerSeries.coeff_prod]
  refine (v.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ finsuppAntidiag s d, (∏ i ∈ s, A i) * Additive.toMul (ρ d) :=
      Finset.sum_le_sum (abv_coeff_decomposition_prod_profile_le v s f A ρ hf d)
    _ = _ := by simp [nsmul_eq_mul]

/-- The factor from local values separates from the derivative radius
also at a finite place. -/
theorem abv_coeff_formal_prod_profile_le_of_isNonarchimedean (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPowerSeries σ F) (A : ι → ℝ) (ρ : (σ →₀ ℕ) →+ Additive ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hρ : ∀ e, 0 ≤ Additive.toMul (ρ e))
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, v (MvPowerSeries.coeff e (f i)) ≤ A i * Additive.toMul (ρ e))
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (∏ i ∈ s, f i)) ≤ (∏ i ∈ s, A i) * Additive.toMul (ρ d) := by
  classical
  rw [MvPowerSeries.coeff_prod]
  exact abv_nonarchimedean_sum_le_const v hv _ _
    (mul_nonneg (Finset.prod_nonneg hA) (hρ d))
    (abv_coeff_decomposition_prod_profile_le v s f A ρ hf d)

/-- A common radius raised to the total Taylor degree. -/
noncomputable def formalTotalDegreeRadius (B : ℝ) : (σ →₀ ℕ) →+ Additive ℝ where
  toFun d := Additive.ofMul (B ^ d.degree)
  map_zero' := by change B ^ (0 : σ →₀ ℕ).degree = 1; simp
  map_add' d e := by change B ^ (d + e).degree = B ^ d.degree * B ^ e.degree; rw [map_add, pow_add]

/-- At every place, the coefficient radius separates from the bounds
on the values of the individual normalized factors. -/
theorem abv_coeff_formal_prod_scale_le (v : AbsoluteValue F ℝ)
    (s : Finset ι) [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPowerSeries σ F) (A : ι → ℝ) (B : ℝ)
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, v (MvPowerSeries.coeff e (f i)) ≤ A i * B ^ e.degree)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (∏ i ∈ s, f i)) ≤
      ((finsuppAntidiag s d).card : ℝ) * ((∏ i ∈ s, A i) * B ^ d.degree) := by
  let ρ := formalTotalDegreeRadius (σ := σ) B
  exact abv_coeff_formal_prod_profile_le v s f A ρ hf d

/-- The factor from local values separates from the derivative radius
also at a finite place. -/
theorem abv_coeff_formal_prod_scale_le_of_isNonarchimedean (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPowerSeries σ F) (A : ι → ℝ) (B : ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, v (MvPowerSeries.coeff e (f i)) ≤ A i * B ^ e.degree)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (∏ i ∈ s, f i)) ≤ (∏ i ∈ s, A i) * B ^ d.degree := by
  let ρ := formalTotalDegreeRadius (σ := σ) B
  exact abv_coeff_formal_prod_profile_le_of_isNonarchimedean v hv s f A ρ hA
    (fun e => pow_nonneg hB e.degree) hf d

/-- At every place, the coefficient of a product is bounded by the coefficient
radius to its order, times the exact number of Leibniz decompositions. -/
theorem abv_coeff_formal_prod_le (v : AbsoluteValue F ℝ)
    (s : Finset ι) [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPowerSeries σ F) (B : ℝ)
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, v (MvPowerSeries.coeff e (f i)) ≤ B ^ e.degree)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (∏ i ∈ s, f i)) ≤
      ((finsuppAntidiag s d).card : ℝ) * B ^ d.degree := by
  simpa only [Finset.prod_const_one, one_mul] using
    abv_coeff_formal_prod_scale_le v s f (fun _ => 1) B
      (fun i hi e => by simpa only [one_mul] using hf i hi e) d

/-- At a finite place the Leibniz expansion incurs no counting factor. -/
theorem abv_coeff_formal_prod_le_of_isNonarchimedean (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPowerSeries σ F) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, v (MvPowerSeries.coeff e (f i)) ≤ B ^ e.degree)
    (d : σ →₀ ℕ) :
    v (MvPowerSeries.coeff d (∏ i ∈ s, f i)) ≤ B ^ d.degree := by
  simpa only [Finset.prod_const_one, one_mul] using
    abv_coeff_formal_prod_scale_le_of_isNonarchimedean v hv s f (fun _ => 1) B
      (fun _ _ => zero_le_one) hB (fun i hi e => by simpa only [one_mul] using hf i hi e) d

end GonalityDensity

#print axioms GonalityDensity.abv_coeff_formal_prod_le
#print axioms GonalityDensity.abv_coeff_formal_prod_le_of_isNonarchimedean
