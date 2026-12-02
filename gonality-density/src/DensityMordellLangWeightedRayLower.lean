import DensityMordellLangHilbertRays
import DensityMordellLangPolynomialGrowth
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive leading coefficient on a sufficiently close integer ray

A strict lower bound for the unperturbed top coefficient survives
after moving to an integer ray of direction (s, 1) with large s.
On that ray it gives the eventual lower bound on the actual polynomial.
-/

open Filter MvPolynomial
open scoped Topology

namespace GonalityDensity

noncomputable section

/-- Small perturbation of the first coordinate axis, with one bound
that works for every sufficiently large integer parameter on the ray. -/
theorem exists_weightedRay_polynomial_lower_bound (Q : MvPolynomial (Fin 2) ℝ)
    (d : ℕ) (hQ : Q.totalDegree ≤ d) (A δ : ℝ) (hδ : 0 < δ)
    (hA : A < (polynomialRay ![(1 : ℝ), 0] Q).coeff d) :
    ∃ s : ℕ, 0 < s ∧ 1 ≤ δ * (s : ℝ) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      A * ((s * n : ℕ) : ℝ) ^ d ≤ (polynomialRay ![(s : ℝ), 1] Q).eval (n : ℝ) := by
  let H := homogeneousComponent d Q
  let f (x : ℝ) := MvPolynomial.eval ![(1 : ℝ), x] H
  have hF : Continuous f := by
    apply (MvPolynomial.continuous_eval (p := H)).comp
    apply continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  let t (s : ℕ) := (1 : ℝ) / s
  have hT : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hA' : A < f 0 := by simpa only [coeff_polynomialRay] using hA
  have hEvent : ∀ᶠ s : ℕ in atTop, t s < δ ∧ A < f (t s) :=
    (hT.eventually_lt_const hδ).and ((hF.continuousAt.tendsto.comp hT).eventually_const_lt hA')
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hEvent
  let s := max 1 s₀
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hS := hs₀ s (le_max_right _ _)
  have hS₁ : 1 ≤ δ * (s : ℝ) := ((div_lt_iff₀ hsR).mp hS.1).le
  let P := polynomialRay ![(s : ℝ), 1] Q
  have hP : P.natDegree ≤ d := (natDegree_polynomialRay_le _ _).trans hQ
  have hDir : (s : ℝ) • ![(1 : ℝ), t s] = ![(s : ℝ), 1] := by
    funext i
    fin_cases i <;> simp [t, smul_eq_mul, hsR.ne']
  have hCoeff : P.coeff d = (s : ℝ) ^ d * f (t s) := by
    change (polynomialRay ![(s : ℝ), 1] Q).coeff d = _
    rw [coeff_polynomialRay, ← hDir]
    exact (homogeneousComponent_isHomogeneous d Q).eval_smul _ _
  let η := (P.coeff d - A * (s : ℝ) ^ d) / 2
  have hη : 0 < η := by
    unfold η
    rw [hCoeff, mul_comm A, ← mul_sub]
    exact div_pos (mul_pos (pow_pos hsR _) (sub_pos.mpr hS.2)) (by positivity)
  obtain ⟨n₀, hN⟩ := eventually_abs_eval_sub_coeff_pow_le P d hP η hη
  refine ⟨s, hs, hS₁, n₀, fun n hn => ?_⟩
  have hEval := (abs_le.mp (hN n (by exact_mod_cast hn))).1
  have hCoeffLe : A * (s : ℝ) ^ d ≤ P.coeff d - η := by
    unfold η at hη ⊢
    linarith only [hη]
  have hPow : 0 ≤ (n : ℝ) ^ d := pow_nonneg (Nat.cast_nonneg _) _
  rw [Nat.cast_mul, mul_pow, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hCoeffLe hPow).trans ?_
  change (P.coeff d - η) * (n : ℝ) ^ d ≤ P.eval (n : ℝ)
  rw [sub_mul]
  linarith only [hEval]

end
end GonalityDensity

#print axioms GonalityDensity.exists_weightedRay_polynomial_lower_bound
