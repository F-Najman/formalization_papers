import DensityMordellLangPolynomialGrowth
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Order.Field

/-!
# A uniform bound on the weighted Cartier loss

There is room between one half and three quarters of the ambient
leading coefficient. Choosing a small ray perturbation and one
polynomial error tolerance uses that margin simultaneously for every
term of the sum.
-/

open Finset Filter
open scoped Topology

namespace GonalityDensity

noncomputable section

/-- A small positive error and perturbation preserve the numerical margin. -/
theorem exists_weighted_loss_tolerance (u : ℕ) (ε A B : ℝ)
    (hA : 0 < A) (hVol : B * ε * 2 ^ u ≤ A / 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (B + δ) * (δ + ε) * (2 + δ) ^ u < 3 * A / 4 := by
  let f (t : ℝ) := (B + t) * (t + ε) * (2 + t) ^ u
  have h₀ : f 0 < 3 * A / 4 := by
    simp only [f, add_zero, zero_add]
    linarith
  have hCont : ContinuousAt f (0 : ℝ) := by
    unfold f
    fun_prop
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp (hCont.eventually_lt_const h₀)
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ, min_le_right _ _, hR ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
  exact hδr

/-- A single bound on high twists on the Cartier cut controls the entire
section loss for every d, b, and c in the prescribed range. -/
theorem sum_weighted_cartier_loss_le (H : ℕ → ℝ) (u n₀ : ℕ) (C ε δ : ℝ)
    (hC : 0 ≤ C) (hε : ε ≤ 1) (hδ : 0 ≤ δ)
    (hH : ∀ n : ℕ, n₀ ≤ n → H n ≤ C * (n : ℝ) ^ u)
    (d b c : ℕ) (hd : n₀ ≤ d) (hb : (b : ℝ) ≤ δ * (d : ℝ))
    (hc : (c : ℝ) ≤ ε * (d : ℝ)) :
    ∑ j ∈ range (b + c), H (2 * d + b - j) ≤
      C * (δ + ε) * (2 + δ) ^ u * (d : ℝ) ^ (u + 1) := by
  have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hc' : c ≤ d := by
    have hcR : (c : ℝ) ≤ (d : ℝ) := hc.trans (by simpa using mul_le_mul_of_nonneg_right hε hd₀)
    exact_mod_cast hcR
  have hCount : ((b + c : ℕ) : ℝ) ≤ (δ + ε) * (d : ℝ) := by
    rw [Nat.cast_add, add_mul]
    exact add_le_add hb hc
  let M := C * ((2 + δ) * (d : ℝ)) ^ u
  have hM : 0 ≤ M := mul_nonneg hC (pow_nonneg (by positivity) _)
  have hTerm (j : ℕ) (hj : j ∈ range (b + c)) : H (2 * d + b - j) ≤ M := by
    have hj' := mem_range.mp hj
    have hLower : n₀ ≤ 2 * d + b - j := by omega
    have hUpperNat : 2 * d + b - j ≤ 2 * d + b := Nat.sub_le _ _
    have hUpper : ((2 * d + b - j : ℕ) : ℝ) ≤ (2 + δ) * (d : ℝ) := by
      refine (show ((2 * d + b - j : ℕ) : ℝ) ≤ ((2 * d + b : ℕ) : ℝ) from
        by exact_mod_cast hUpperNat).trans ?_
      push_cast
      rw [add_mul]
      exact add_le_add_right hb _
    exact (hH _ hLower).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hUpper _) hC)
  calc
    _ ≤ ∑ j ∈ range (b + c), M := sum_le_sum hTerm
    _ = ((b + c : ℕ) : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ (δ + ε) * (d : ℝ) * M := mul_le_mul_of_nonneg_right hCount hM
    _ = _ := by unfold M; rw [mul_pow, pow_succ]; ring

/-- The section bound after Cartier restriction. The two polynomial
coefficients are the only numerical inputs. -/
theorem Cartier_weighted_section_lower_bound
    (U V : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (u : ℕ) (ε A B : ℝ)
    (hε₁ : ε ≤ 1) (hA : 0 < A) (hB : 0 ≤ B)
    (hVol : B * ε * 2 ^ u ≤ A / 2)
    (hComparison : ∀ d b c : ℕ, c ≤ 2 * d →
      U d b ≤ V d c + ∑ j ∈ range (b + c), H (2 * d + b - j))
    (hCut : ∃ Q : Polynomial ℝ, Q.natDegree ≤ u ∧ Q.coeff u ≤ B ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, H n = Q.eval (n : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ b c : ℕ,
      (b : ℝ) ≤ δ * (d : ℝ) → (c : ℝ) ≤ ε * (d : ℝ) →
      A * (d : ℝ) ^ (u + 1) ≤ U d b → A / 4 * (d : ℝ) ^ (u + 1) ≤ V d c := by
  obtain ⟨δ, hδ, hδ₁, hMargin⟩ := exists_weighted_loss_tolerance u ε A B hA hVol
  obtain ⟨Q, hQ, hB', n₀, hQ'⟩ := hCut
  obtain ⟨n₁, hn₁⟩ := eventually_abs_eval_sub_coeff_pow_le Q u hQ δ hδ
  let d₀ := max n₀ n₁
  have hHigh (n : ℕ) (hn : d₀ ≤ n) : H n ≤ (B + δ) * (n : ℝ) ^ u := by
    rw [hQ' n ((le_max_left _ _).trans hn)]
    have hAbs := hn₁ n (by exact_mod_cast (le_max_right n₀ n₁).trans hn)
    have hp : 0 ≤ (n : ℝ) ^ u := pow_nonneg (Nat.cast_nonneg _) _
    rw [add_mul]
    linarith only [(abs_le.mp hAbs).2, mul_le_mul_of_nonneg_right hB' hp]
  refine ⟨δ, hδ, hδ₁, d₀, fun d hd b c hb hc hU => ?_⟩
  have hc' : c ≤ d := by
    have hcR : (c : ℝ) ≤ (d : ℝ) := hc.trans (by
      simpa using mul_le_mul_of_nonneg_right hε₁ (Nat.cast_nonneg d))
    exact_mod_cast hcR
  have hS := sum_weighted_cartier_loss_le H u d₀ (B + δ) ε δ
    (add_nonneg hB hδ.le) hε₁ hδ.le hHigh d b c hd hb hc
  have hPow : 0 ≤ (d : ℝ) ^ (u + 1) := pow_nonneg (Nat.cast_nonneg _) _
  have hLoss := hS.trans (mul_le_mul_of_nonneg_right hMargin.le hPow)
  have hCompare := hComparison d b c (by omega)
  linarith only [hLoss, hCompare, hU]

end
end GonalityDensity

#print axioms GonalityDensity.exists_weighted_loss_tolerance
#print axioms GonalityDensity.sum_weighted_cartier_loss_le
#print axioms GonalityDensity.Cartier_weighted_section_lower_bound
