import DensityMordellLangImplicitNonarchimedean
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import Mathlib.Data.Finsupp.Option

/-!
# Finite-place implicit bound for a shifted polynomial

The coefficient bound is preserved under shifting by integral
coordinates. Substituting any formal implicit root then gives the
finite-place Taylor estimate.
-/

open Finset Finsupp MvPolynomial

namespace GonalityDensity

noncomputable section

variable {F σ : Type*} [Field F]

private theorem abv_natCast_le_one (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (n : ℕ) :
    v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hv _ _).trans (max_le ih (by simp))

/-- Integral translation preserves a uniform bound on every coefficient
at a nonarchimedean absolute value. -/
theorem abv_coeff_taylor_le (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (P : MvPolynomial σ F) (x : σ → F) (hx : ∀ i, v (x i) ≤ 1)
    (B : ℝ) (hB : ∀ m, v (P.coeff m) ≤ B) (d : σ →₀ ℕ) :
    v ((taylor x P).coeff d) ≤ B := by
  classical
  have hB₀ : 0 ≤ B := (v.nonneg _).trans (hB 0)
  rw [coeff_taylor, eval_eq]
  refine abv_nonarchimedean_sum_le_const v hv _ _ hB₀ fun m _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _) ?_).trans ?_
  · rw [map_prod]
    exact prod_le_one₀ (fun _ _ => v.nonneg _) (fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hx i))
  · rw [hasseDeriv_coeff, map_mul, mul_comm]
    exact (mul_le_of_le_one_right (v.nonneg _) (abv_natCast_le_one v hv _)).trans (hB _)

private theorem aeval_option_formal_monomial (f : MvPowerSeries σ F) (m : Option σ →₀ ℕ) (c : F) :
    aeval (fun j : Option σ => j.elim f MvPowerSeries.X) (monomial m c) =
      MvPowerSeries.monomial m.some c * f ^ m none := by
  rw [aeval_monomial, MvPowerSeries.algebraMap_apply]
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Option.elim_some, Option.elim_none, MvPowerSeries.monomial_eq']
  ac_rfl

/-- Finite-place estimate from a polynomial whose first-order dependent
coefficient is nonzero. -/
theorem abv_coeff_implicitTaylor_le (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (Q : MvPolynomial (Option σ) F) (B : ℝ) (hB : ∀ m, v (Q.coeff m) ≤ B)
    (hr : Q.coeff (single none 1) ≠ 0) (f : MvPowerSeries σ F)
    (hZero : MvPowerSeries.coeff 0 f = 0)
    (hEq : aeval (fun j : Option σ => j.elim f MvPowerSeries.X) Q = 0)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    v (MvPowerSeries.coeff d f) ≤ (B / v (Q.coeff (single none 1))) ^ (2 * d.degree - 1) := by
  classical
  let n : Option σ →₀ ℕ := single none 1
  let r := Q.coeff n
  let S := Q.support.erase n
  let summand (i : Option σ →₀ ℕ) := MvPowerSeries.monomial i.some (Q.coeff i) * f ^ i none
  have hMem : n ∈ Q.support := MvPolynomial.mem_support_iff.mpr hr
  have hn : summand n = MvPowerSeries.C r * f := by
    simp [summand, n, r, MvPowerSeries.monomial_zero_eq_C]
  have hEval : (∑ i ∈ Q.support, summand i) = 0 := by
    rw [Q.as_sum, map_sum] at hEq
    simpa only [summand, aeval_option_formal_monomial] using hEq
  have hEq' : MvPowerSeries.C r * f + (∑ i ∈ S, summand i) = 0 := by
    rw [← hn, add_comm]
    exact (sum_erase_add _ _ hMem).trans hEval
  have hOther (i : Option σ →₀ ℕ) (hi : i ∈ S) : i.some ≠ 0 ∨ i none ≠ 1 := by
    by_contra! h
    have hi' : i ≠ n := ne_of_mem_erase hi
    apply hi'
    rw [← Finsupp.optionElim_some i, h.1, h.2, Finsupp.optionElim_zero]
  exact abv_coeff_implicitPowerSeries_le v hv f hZero r hr B (hB n) S Finsupp.some
    (fun i => i none) Q.coeff hOther (fun _ _ => hB _) hEq' d hd

/-- Apply the finite-place estimate after translating the original
polynomial to the chosen integral coordinate values. -/
theorem abv_coeff_implicitTaylor_of_integral_coordinates_le
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (P : MvPolynomial (Option σ) F) (x : Option σ → F) (hx : ∀ i, v (x i) ≤ 1)
    (B : ℝ) (hB : ∀ m, v (P.coeff m) ≤ B)
    (hr : eval x (pderiv none P) ≠ 0) (f : MvPowerSeries σ F)
    (hZero : MvPowerSeries.coeff 0 f = 0)
    (hEq : aeval (fun j : Option σ => MvPowerSeries.C (x j) + j.elim f MvPowerSeries.X) P = 0)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    v (MvPowerSeries.coeff d f) ≤ (B / v (eval x (pderiv none P))) ^ (2 * d.degree - 1) := by
  classical
  let e : MvPolynomial (Option σ) F →ₐ[F] MvPowerSeries σ F :=
    aeval (fun j : Option σ => j.elim f MvPowerSeries.X)
  have hShift : e.comp (taylor x) =
      aeval (fun j : Option σ => MvPowerSeries.C (x j) + j.elim f MvPowerSeries.X) := by
    ext j
    simp [e, taylor_X, MvPowerSeries.algebraMap_apply, add_comm]
  have hQ : (taylor x P).coeff (single none 1) = eval x (pderiv none P) := by
    rw [coeff_taylor, show hasseDeriv (single none 1) P = pderiv none P from by
      simpa using factorial_smul_hasseDeriv_single (R := F) none 1 P]
  rw [← hQ]
  refine abv_coeff_implicitTaylor_le v hv (taylor x P) B
    (abv_coeff_taylor_le v hv P x hx B hB) (by rwa [hQ]) f hZero ?_ d hd
  change (e.comp (taylor x)) P = 0
  rw [hShift]
  exact hEq

end
end GonalityDensity

#print axioms GonalityDensity.abv_coeff_taylor_le
#print axioms GonalityDensity.abv_coeff_implicitTaylor_le
#print axioms GonalityDensity.abv_coeff_implicitTaylor_of_integral_coordinates_le
