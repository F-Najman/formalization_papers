import DensityMordellLangHilbertSamuel
import DensityMordellLangWeightedJetAsymptotic
import TauCeti.RingTheory.MvPowerSeries.Ideal

/-! # Normalized Hilbert–Samuel lengths on a formal coordinate slice -/

namespace GonalityDensity

open Filter Topology IsLocalRing
open scoped ENNReal

/-- The coefficient of degree `d` is the limit of a polynomial divided by
`n ^ d` when the degree of the polynomial is at most `d`. -/
theorem tendsto_eval_div_pow_of_natDegree_le (P : Polynomial ℝ) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    Tendsto (fun n : ℕ ↦ P.eval (n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 (P.coeff d)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hsum := tendsto_finsetSum (Finset.range (d + 1)) fun i _ ↦
    (hinv.pow (d - i)).const_mul (P.coeff i)
  have hval : (∑ i ∈ Finset.range (d + 1), P.coeff i * (0 : ℝ) ^ (d - i)) = P.coeff d := by
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      simp [zero_pow (by omega : d - i ≠ 0)]
  rw [hval] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [P.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hd), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hsplit : d = i + (d - i) := by omega
  have hnonzero : (n : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc, inv_pow]
  congr 1
  have heq : (n : ℝ) ^ d = (n : ℝ) ^ i * (n : ℝ) ^ (d - i) :=
    (congrArg (fun j : ℕ ↦ (n : ℝ) ^ j) hsplit).trans (pow_add _ _ _)
  rw [heq]
  field_simp

/-- A real polynomial bounded by a sequence with finite normalized growth
of degree `d` has degree at most `d`. -/
theorem natDegree_le_of_eventually_bounded_by_normalized
    (P : Polynomial ℝ) {d : ℕ} {upper : ℕ → ℝ} {c : ℝ}
    (hupper : Tendsto (fun n : ℕ ↦ upper n / (n : ℝ) ^ d) atTop (𝓝 c))
    (hlo : ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : ℝ))
    (hhi : ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) ≤ upper n) : P.natDegree ≤ d := by
  by_contra! hd
  have hP : P ≠ 0 := by
    intro h
    simp [h] at hd
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hz : (0 : ℝ) ^ (P.natDegree - d) = 0 := zero_pow (by omega)
  have hmul := hupper.mul (hinv.pow (P.natDegree - d))
  rw [hz, mul_zero] at hmul
  have hup : Tendsto (fun n : ℕ ↦ upper n / (n : ℝ) ^ P.natDegree) atTop (𝓝 0) := by
    apply hmul.congr'
    filter_upwards with n
    rw [inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_of_le hd.le]
  have hpos := tendsto_eval_div_pow_of_natDegree_le P (le_refl P.natDegree)
  have h0 : Tendsto (fun n : ℕ ↦ P.eval (n : ℝ) / (n : ℝ) ^ P.natDegree) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hlo] with n hn
      exact div_nonneg hn (by positivity)
    · filter_upwards [hhi] with n hn
      exact div_le_div_of_nonneg_right hn (by positivity)
  exact (Polynomial.leadingCoeff_ne_zero.mpr hP) (tendsto_nhds_unique hpos h0)

end GonalityDensity

#print axioms GonalityDensity.tendsto_eval_div_pow_of_natDegree_le
#print axioms GonalityDensity.natDegree_le_of_eventually_bounded_by_normalized
