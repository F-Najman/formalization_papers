import X1191.SiegelOrders

/-! Streng's leading factor i and the classical Siegel normalization. -/

open Complex TauCeti.ModularForm
open _root_.UpperHalfPlane hiding I
open scoped Real

namespace X1191.SiegelOrders
open CuspOrders
noncomputable section

/-- Streng's product for the label k, with the factor i used in the manuscript.
The variable q is exp(2πiτ), and x is the fraction k/191. -/
def paperH (k : Idx) (τ : ℍ) : ℂ :=
  let x : ℝ := (label k : ℝ) / 191
  let q := cexp (2 * π * I * (τ : ℂ))
  let w := cexp (2 * π * I * (x * (τ : ℂ)))
  I * cexp (π * I * bernoulliFun 2 x * (τ : ℂ)) * (1 - w) *
    ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * cexp (-(2 * π * I * (x * (τ : ℂ)))))

theorem paperH_eq (k : Idx) (τ : ℍ) :
    paperH k τ = -I * siegelFunction (parameter k) τ := by
  simp [paperH, siegelFunction, parameter]
  ring

/-- The two normalizations give the same function for every admissible exponent vector. -/
theorem paper_product_eq (e : Vector) (s : ℤ) (h : Admissible e s) (τ : ℍ) :
    (∏ k, paperH k τ ^ e k) = product e τ := by
  simp_rw [paperH_eq, mul_zpow]
  rw [Finset.prod_mul_distrib]
  have hc : (-I) ≠ (0 : ℂ) := neg_ne_zero.mpr I_ne_zero
  have hp : ∀ t : Finset Idx, (∏ k ∈ t, (-I) ^ e k) = (-I) ^ (∑ k ∈ t, e k) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hc]
  rw [hp, h.1, zpow_mul, show (-I) ^ (12 : ℤ) = 1 by norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im], one_zpow, one_mul]
  rfl

#print axioms paper_product_eq
end
end X1191.SiegelOrders
