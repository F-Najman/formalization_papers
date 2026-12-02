import Paper63AnalyticGonality

/-! # The uniform estimates for levels away from 6, 30 and 210 -/

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Theorem12
open scoped MatrixGroups

namespace Paper63
noncomputable section

variable {N : ℕ} (Γ : Subgroup SL(2, ℤ)) (hΓ : Gamma N ≤ Γ)
local notation "γ" => (gonality ℂ (MeromorphicFunction (analyticCurve Γ)) : ℚ)
local notation "D" => (modularIndex Γ : ℚ)

include hΓ
private theorem bound_at_prime (p c : ℕ) [Fact p.Prime] (hp : ¬ p ∣ N)
    (hc : 1 / (c : ℚ) ≤ gonalityCoefficient p) : D / c ≤ γ := by
  have hn : N ≠ 0 := fun h ↦ hp (h ▸ dvd_zero p)
  calc
    D / c = (1 / (c : ℚ)) * D := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans
      (analytic_gonality_bound Γ hΓ hn.bot_lt hp)

theorem analytic_gonality_div_sixty (h6 : ¬ 6 ∣ N) : D / 60 ≤ γ := by
  by_cases h2 : 2 ∣ N
  · have h3 : ¬ 3 ∣ N := fun h ↦ h6 ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h)
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact bound_at_prime Γ hΓ 3 60 h3 (by norm_num [gonalityCoefficient])
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact bound_at_prime Γ hΓ 2 60 h2 (by norm_num [gonalityCoefficient])

theorem analytic_gonality_div_seventyEight (h30 : ¬ 30 ∣ N) : D / 78 ≤ γ := by
  by_cases h6 : 6 ∣ N
  · have h5 : ¬ 5 ∣ N := fun h ↦ h30 ((by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h)
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact bound_at_prime Γ hΓ 5 78 h5 (by norm_num [gonalityCoefficient])
  · have hd := analytic_gonality_div_sixty Γ hΓ h6
    linarith [Nat.cast_nonneg (α := ℚ) (modularIndex Γ)]

theorem analytic_gonality_div_oneHundred (h210 : ¬ 210 ∣ N) : D / 100 ≤ γ := by
  by_cases h30 : 30 ∣ N
  · have h7 : ¬ 7 ∣ N := fun h ↦ h210 ((by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30 h)
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact bound_at_prime Γ hΓ 7 100 h7 (by norm_num [gonalityCoefficient])
  · have hd := analytic_gonality_div_seventyEight Γ hΓ h30
    linarith [Nat.cast_nonneg (α := ℚ) (modularIndex Γ)]

end
end Paper63

#print axioms Paper63.analytic_gonality_div_sixty
#print axioms Paper63.analytic_gonality_div_seventyEight
#print axioms Paper63.analytic_gonality_div_oneHundred
