import Remark35ComplexSharp
import Theorem12

/-! # Theorem 1.2 on the compactified analytic modular curve -/

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise Manifold

namespace Paper63
open Theorem12
noncomputable section

/-- The good-prime estimate for the meromorphic function field of the original
compactified analytic quotient, including levels 1, 2 and 3. -/
theorem analytic_gonality_bound {N p : ℕ} [Fact p.Prime] (Γ : Subgroup SL(2, ℤ))
    (hΓ : Gamma N ≤ Γ) (hN : 0 < N) (hpN : ¬ p ∣ N) :
    gonalityCoefficient p * modularIndex Γ ≤
      (gonality ℂ (MeromorphicFunction (analyticCurve Γ)) : ℚ) := by
  let : NeZero N := ⟨hN.ne'⟩
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  let : CompactSpace (analyticCurve Γ) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R Γ).compactSpace_compactifiedQuotient
  obtain ⟨f, hf⟩ := Remark35Complex.exists_map_degree_eq_gonality (X := analyticCurve Γ)
  have prime := (Fact.out : p.Prime)
  let M := (p+1)^2 * N
  have hfine : 4 ≤ M :=
    (by nlinarith [prime.two_le] : 4 ≤ (p+1)^2).trans (Nat.le_mul_of_pos_right _ hN)
  let : NeZero M := ⟨by omega⟩
  let : NeZero (M^2) := ⟨pow_ne_zero _ (NeZero.ne M)⟩
  let : Fact (4 ≤ M^2) := ⟨by nlinarith⟩
  have hΓM : Gamma M ≤ Γ := (gamma_le_of_dvd (dvd_mul_left N ((p+1)^2))).trans hΓ
  have hpM : ¬ p ∣ M := by
    intro h
    obtain hpow | hn := prime.dvd_mul.mp h
    · have h1 := Nat.dvd_sub (prime.dvd_of_dvd_pow hpow) (dvd_refl p)
      exact prime.not_dvd_one (by simpa using h1)
    · exact hpN hn
  rw [← hf]
  exact analytic_pencil_bound_of_gammaOne_comparison hfine hΓM p hpM
    (Remark35ComplexComparison.gammaOne_gonality_le_analytic_degree (M^2) (by nlinarith)) f

/-- Both characteristics in Theorem 1.2 with the analytic quotient over ℂ. -/
theorem theorem12_analytic_and_reduction {p N : ℕ} [Fact p.Prime] (Γ : Subgroup SL(2, ℤ))
    (hΓ : Gamma N ≤ Γ) (hN : 0 < N) (hpN : ¬ p ∣ N) :
    gonalityCoefficient p * modularIndex Γ ≤
      (gonality ℂ (MeromorphicFunction (analyticCurve Γ)) : ℚ) ∧
    gonalityCoefficient p * modularIndex Γ ≤
      (gonality (AlgebraicClosure (ZMod p)) (reducedCongruenceField p N hN hpN Γ) : ℚ) :=
  ⟨analytic_gonality_bound Γ hΓ hN hpN, (theorem12 Γ hΓ hN hpN).2⟩

end
end Paper63

#print axioms Paper63.theorem12_analytic_and_reduction
