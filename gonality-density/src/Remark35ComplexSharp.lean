import Remark35ComplexComparison

/-! The exact complex gonality statement of Remark 3.5. -/

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise Manifold

namespace Remark35Complex
open Theorem12 Remark35ComplexComparison
noncomputable section

private theorem analytic_pencil_div_sixty_of_prime {N p : ℕ} [NeZero N] [Fact p.Prime]
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ) (hp : p = 2 ∨ p = 3) (hpN : ¬ p ∣ N)
    (f : FiniteHolomorphicMap (analyticCurve Γ) (OnePoint ℂ)) :
    (modularIndex Γ : ℚ) / 60 ≤ (degree f : ℚ) := by
  let M := 5 * N
  have h5 : 5 ≤ M := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  let : NeZero M := ⟨by omega⟩
  have hΓM : Gamma M ≤ Γ := (gamma_le_of_dvd (dvd_mul_left N 5)).trans hΓ
  have hp5 : ¬ p ∣ 5 := by rcases hp with rfl | rfl <;> decide
  have hpM : ¬ p ∣ M := fun h ↦ ((Fact.out : p.Prime).dvd_mul.mp h).elim hp5 hpN
  let : NeZero (M^2) := ⟨pow_ne_zero _ (NeZero.ne M)⟩
  let : Fact (4 ≤ M^2) := ⟨by nlinarith⟩
  have hl := analytic_pencil_bound_of_gammaOne_comparison (M := M) (by omega) hΓM p hpM
    (gammaOne_gonality_le_analytic_degree (M^2) (by nlinarith)) f
  rcases hp with rfl | rfl <;> norm_num at hl ⊢ <;> linarith

/-- The projective-index lower bound for all finite holomorphic pencils on a congruence
quotient of level not divisible by six. -/
theorem analytic_pencil_div_sixty {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) (h6 : ¬ 6 ∣ N)
    (f : FiniteHolomorphicMap (analyticCurve Γ) (OnePoint ℂ)) :
    (modularIndex Γ : ℚ) / 60 ≤ (degree f : ℚ) := by
  let : NeZero N := ⟨fun hz ↦ h6 (hz ▸ dvd_zero 6)⟩
  by_cases h2 : 2 ∣ N
  · have h3 : ¬ 3 ∣ N := fun h ↦ h6 ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h)
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact analytic_pencil_div_sixty_of_prime hΓ (Or.inr rfl) h3 f
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact analytic_pencil_div_sixty_of_prime hΓ (Or.inl rfl) h2 f

/-- The complex gonality in Remark 3.5 equals DΓ / 60 for every congruence subgroup of
level not divisible by six contained in an integral positive-determinant rational conjugate
of Γ(5). -/
theorem remark35_complex {N : ℕ} {Γ H : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) (h6 : ¬ 6 ∣ N) (hle : Γ ≤ H) (a : GL(2, ℚ)⁺)
    (h : ConjAct.toConjAct a.val • (Gamma 5).map (mapGL ℚ) = H.map (mapGL ℚ)) :
    (gonality ℂ (MeromorphicFunction (analyticCurve Γ)) : ℚ) = (modularIndex Γ : ℚ) / 60 := by
  let : NeZero N := ⟨fun hz ↦ h6 (hz ▸ dvd_zero 6)⟩
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  let : CompactSpace (analyticCurve Γ) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R Γ).compactSpace_compactifiedQuotient
  have hlu := gonality_analytic_le_div_sixty hΓ hle a h
  have hm := (Nat.le_div_iff_mul_le (by decide : 0 < 60)).mp hlu
  have hu : (gonality ℂ (MeromorphicFunction (analyticCurve Γ)) : ℚ) * 60 ≤ modularIndex Γ := by
    exact_mod_cast hm
  obtain ⟨f, hf⟩ := exists_map_degree_eq_gonality (X := analyticCurve Γ)
  have hl := analytic_pencil_div_sixty hΓ h6 f
  rw [hf] at hl
  exact le_antisymm ((le_div_iff₀ (by decide : (0 : ℚ) < 60)).mpr hu) hl

#print axioms analytic_pencil_div_sixty
#print axioms remark35_complex

end
end Remark35Complex
