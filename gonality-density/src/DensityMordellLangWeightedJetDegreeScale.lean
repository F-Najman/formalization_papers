import DensityMordellLangWeightedFormalNorm

open scoped ENNReal

namespace GonalityDensity

/-- Enlarging all index denominators by one positive integer divides the
weighted jet threshold by the same integer. -/
theorem mem_weightedJetIdeal_of_degreeScale
    {σ k : Type*} [CommRing k] {F : MvPowerSeries σ k} {r : σ → ℕ}
    (c : ℕ) (hc : 0 < c) (t : ℝ)
    (h : F ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) (ENNReal.ofReal t)) :
    F ∈ weightedJetIdeal (fun i ↦ ((c*r i : ℕ) : ℝ≥0∞)⁻¹) (ENNReal.ofReal (t/c)) := by
  classical
  have hc₀ : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hcTop : (c : ℝ≥0∞) ≠ ⊤ := by simp
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  apply mem_weightedJetIdeal_iff.mpr
  intro d hd
  apply mem_weightedJetIdeal_iff.mp h d
  have hweight : d.weight (fun i ↦ ((c*r i : ℕ) : ℝ≥0∞)⁻¹) =
      (c : ℝ≥0∞)⁻¹ * d.weight (fun i ↦ (r i : ℝ≥0∞)⁻¹) := by
    simp only [Finsupp.weight_apply,Finsupp.sum,Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hc₀) (Or.inl hcTop),nsmul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl
  rw [hweight,ENNReal.ofReal_div_of_pos hcR,ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul] at hd
  have h₀ : (c : ℝ≥0∞)⁻¹ ≠ 0 := by simp [hcTop]
  have hTop : (c : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [hc₀]
  exact (ENNReal.mul_lt_mul_iff_left h₀ hTop).mp (by simpa only [mul_comm] using hd)

end GonalityDensity

#print axioms GonalityDensity.mem_weightedJetIdeal_of_degreeScale
