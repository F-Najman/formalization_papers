import Theorem12Statements
import Theorem12ComplexPrincipal
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-! # Theorem 1.2 -/

open TauCeti
open IgusaMarkedTower IgusaPrincipalMass
open scoped MatrixGroups

namespace Theorem12

noncomputable section

local notation "Fpbar[" p "]" => AlgebraicClosure (ZMod p)

/-- The complex lower bound for a congruence subgroup in any fine presentation
prime to the chosen prime. -/
theorem theorem12_complex {p M : ℕ} [Fact p.Prime] [NeZero M]
    (h4 : 4 ≤ M) (hpM : ¬ p ∣ M) (z : fullLevelScheme ℂ M)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    gonalityCoefficient p * modularIndex Γ ≤
      (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) :=
  theorem12_complex_of_principal (complexPrincipalBound p) h4 hpM z Γ hΓ

/-- The complex lower bound on the same quotient field for every good prime
at the original level. -/
theorem theorem12_fixed_complex {p N : ℕ} [Fact p.Prime]
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (hpN : ¬ p ∣ N) :
    gonalityCoefficient p * modularIndex Γ ≤ (gonality ℂ (fixedComplexCongruenceField N Γ) : ℚ) :=
  theorem12_fixed_complex_of_principal (complexPrincipalBound p) Γ hΓ hpN

/-- Theorem 1.2 with a fixed complex quotient at the original level and the geometric
quotient over the algebraic closure of the residue field at the given good prime. -/
theorem theorem12 {p N : ℕ} [Fact p.Prime]
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ)
    (hN : 0 < N) (hpN : ¬ p ∣ N) :
    gonalityCoefficient p * modularIndex Γ ≤ (gonality ℂ (fixedComplexCongruenceField N Γ) : ℚ) ∧
      gonalityCoefficient p * modularIndex Γ ≤
        (gonality Fpbar[p] (reducedCongruenceField p N hN hpN Γ) : ℚ) :=
  theorem12_fixed_complex_and_geometric_of_principal (complexPrincipalBound p) Γ hΓ hN hpN

/-- Both bounds in any shared fine presentation prime to the chosen prime. -/
theorem theorem12_all_presentations {p N M : ℕ} [Fact p.Prime] [NeZero M]
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ)
    (hNM : N ∣ M) (h4 : 4 ≤ M) (hpM : ¬ p ∣ M)
    (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M) :
    gonalityCoefficient p * modularIndex Γ ≤
        (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
      gonalityCoefficient p * modularIndex Γ ≤
        (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) :=
  theorem12_all_presentations_of_principal (complexPrincipalBound p) Γ hΓ hNM h4 hpM z T

/-- For every original level and good prime, the complex quotient and the
geometric reduction satisfy the lower bound in a common fine presentation. -/
theorem theorem12_complex_and_geometric {p N : ℕ} [Fact p.Prime]
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (hpN : ¬ p ∣ N) :
    ∃ (M : ℕ) (_ : NeZero M) (h4 : 4 ≤ M),
      N ∣ M ∧ ¬ p ∣ M ∧
      ∃ (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M),
        gonalityCoefficient p * modularIndex Γ ≤
            (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
          gonalityCoefficient p * modularIndex Γ ≤
            (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) :=
  theorem12_complex_and_geometric_of_principal (complexPrincipalBound p) Γ hΓ hpN

/-- At a specified good prime 2 or 3, the lower bound is (D_Gamma/60)
in both characteristics. -/
theorem theorem12_div_sixty_all_presentations {p N M : ℕ} [Fact p.Prime] [NeZero M]
    (hp : p = 2 ∨ p = 3) (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ)
    (hNM : N ∣ M) (h4 : 4 ≤ M) (hpM : ¬ p ∣ M)
    (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M) :
    (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
      (modularIndex Γ : ℚ) / 60 ≤
        (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) :=
  theorem12_div_sixty_all_presentations_of_principal (complexPrincipalBound p)
    hp Γ hΓ hNM h4 hpM z T

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The (D_Gamma/60) bound on the fixed complex field when six does not
divide the original level. -/
theorem theorem12_fixed_complex_div_sixty {N : ℕ}
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (h6 : ¬ 6 ∣ N) :
    (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (fixedComplexCongruenceField N Γ) : ℚ) :=
  theorem12_fixed_complex_div_sixty_of_principal
    (complexPrincipalBound 2) (complexPrincipalBound 3) Γ hΓ h6

/-- The complex (D_Gamma/60) bound in every fine presentation whose
level is prime to at least one of 2 and 3. -/
theorem theorem12_complex_div_sixty_all_presentations {M : ℕ} [NeZero M]
    (h4 : 4 ≤ M) (h6M : ¬ 6 ∣ M) (z : fullLevelScheme ℂ M)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) :=
  theorem12_complex_div_sixty_all_presentations_of_principal
    (complexPrincipalBound 2) (complexPrincipalBound 3) h4 h6M z Γ hΓ

/-- When six does not divide the original level, a single good prime supplies
the bound (D_Gamma/60) in both characteristics. -/
theorem theorem12_div_sixty {N : ℕ}
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (h6 : ¬ 6 ∣ N) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (M : ℕ) (_ : NeZero M) (h4 : 4 ≤ M),
      (p = 2 ∨ p = 3) ∧ N ∣ M ∧ ¬ p ∣ M ∧
      ∃ (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M),
        (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
          (modularIndex Γ : ℚ) / 60 ≤
            (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) :=
  theorem12_div_sixty_of_principal (complexPrincipalBound 2) (complexPrincipalBound 3) Γ hΓ h6

/-- The complex (D_Gamma/60) bound when six does not divide the original level. -/
theorem theorem12_complex_div_sixty {N : ℕ}
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (h6 : ¬ 6 ∣ N) :
    ∃ (M : ℕ) (_ : NeZero M) (h4 : 4 ≤ M),
      N ∣ M ∧ ∃ z : fullLevelScheme ℂ M,
        (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) :=
  theorem12_complex_div_sixty_of_principal (complexPrincipalBound 2) (complexPrincipalBound 3)
    Γ hΓ h6

private theorem four_le_1009 : 4 ≤ (1009 : ℕ) := by decide

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 600000 in
/-- At (p=2), the theorem gives complex gonality at least 17 for (X_0(1009)).
The presentation uses level 1009 and allows every complex principal component. -/
theorem gammaZero1009_complex_gonality (z : fullLevelScheme ℂ 1009) :
    17 ≤ gonality ℂ (complexCongruenceField four_le_1009 z (CongruenceSubgroup.Gamma0 1009)) := by
  let Γ := CongruenceSubgroup.Gamma0 1009
  have hs : signs ℤ ≤ Γ := by
    intro g hg
    rcases mem_signs.mp hg with rfl | rfl
    · exact Γ.one_mem
    · exact CongruenceSubgroup.neg_one_mem_Gamma0
  have hD : modularIndex Γ = 1010 := by
    rw [modularIndex, sup_eq_left.mpr hs]
    exact CongruenceSubgroup.Gamma0_prime_index 1009 (by norm_num)
  have h := complexCongruence_gonality_lower four_le_1009 z Γ
    (CongruenceSubgroup.Gamma_le_Gamma0 1009)
    (complexPrincipalBound 2 1009 four_le_1009 (by decide) z)
  rw [hD] at h
  change 17 ≤ gonality ℂ (complexCongruenceField four_le_1009 z Γ)
  omega

#print axioms theorem12_complex
#print axioms theorem12_fixed_complex
#print axioms theorem12
#print axioms theorem12_all_presentations
#print axioms theorem12_complex_and_geometric
#print axioms theorem12_div_sixty_all_presentations
#print axioms theorem12_complex_div_sixty_all_presentations
#print axioms theorem12_fixed_complex_div_sixty
#print axioms theorem12_div_sixty
#print axioms theorem12_complex_div_sixty
#print axioms gammaZero1009_complex_gonality

end
end Theorem12
