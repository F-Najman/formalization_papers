import Theorem12ComplexQuotient
import Theorem12GeometricReduction

/-! # The inequalities in Theorem 1.2 for congruence subgroups -/

open AlgebraicGeometry TauCeti
open IgusaMarkedTower IgusaPrincipalMass IgusaTameCuspInertia
open scoped MatrixGroups

namespace Theorem12

noncomputable section

/-- The coefficient of the projective index in Theorem 1.2. -/
def gonalityCoefficient (p : ℕ) : ℚ := ((p : ℚ) - 1) / (12 * ((p : ℚ) ^ 2 + 1))

/-- The characteristic-zero principal-level estimate at the chosen good prime. -/
def ComplexPrincipalBound (p : ℕ) : Prop :=
  ∀ (M : ℕ) [NeZero M] (h4 : 4 ≤ M) (_ : ¬ p ∣ M) (z : fullLevelScheme ℂ M),
    (p - 1) * modularIndex (CongruenceSubgroup.Gamma M) ≤
      12 * (p ^ 2 + 1) * gonality ℂ (complexPrincipalComponent h4 z).functionField

private theorem rational_bound_of_nat {p D d : ℕ} [Fact p.Prime]
    (H : (p - 1) * D ≤ 12 * (p ^ 2 + 1) * d) :
    gonalityCoefficient p * D ≤ (d : ℚ) := by
  have h : ((p : ℚ) - 1) * D ≤ 12 * ((p : ℚ) ^ 2 + 1) * d := by
    rw [← Nat.cast_one, ← Nat.cast_sub (Fact.out : p.Prime).one_le]
    exact_mod_cast H
  rw [gonalityCoefficient, div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (h.trans_eq (mul_comm _ _))

/-- The rational complex bound in any fine presentation prime to the chosen prime.
The complex quotient field is formed from the level and the component alone. -/
theorem theorem12_complex_of_principal {p M : ℕ} [Fact p.Prime] [NeZero M]
    (hprincipal : ComplexPrincipalBound p) (h4 : 4 ≤ M) (hpM : ¬ p ∣ M)
    (z : fullLevelScheme ℂ M) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    gonalityCoefficient p * modularIndex Γ ≤
      (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) :=
  rational_bound_of_nat (complexCongruence_gonality_lower h4 z Γ hΓ (hprincipal M h4 hpM z))

local notation "Fpbar[" p "]" => AlgebraicClosure (ZMod p)

/-- Both bounds in every common fine tame presentation of a group containing Γ(N). -/
theorem theorem12_all_presentations_of_principal {p N M : ℕ} [Fact p.Prime] [NeZero M]
    (hprincipal : ComplexPrincipalBound p) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (hNM : N ∣ M)
    (h4 : 4 ≤ M) (hpM : ¬ p ∣ M)
    (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M) :
    gonalityCoefficient p * modularIndex Γ ≤
        (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
      gonalityCoefficient p * modularIndex Γ ≤
        (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) := by
  have hΓM := (gamma_le_of_dvd hNM).trans hΓ
  exact ⟨theorem12_complex_of_principal hprincipal h4 hpM z Γ hΓM,
    congruence_geometric_gonality T Γ hΓM⟩

private theorem exists_fine_tame_multiple {p N : ℕ} [Fact p.Prime]
    (hN : 0 < N) (hpN : ¬ p ∣ N) : ∃ M, 4 ≤ M ∧ N ∣ M ∧ ¬ p ∣ M := by
  have hp := (Fact.out : p.Prime)
  have h4 : 4 ≤ (p + 1) ^ 2 := by nlinarith [hp.two_le]
  refine ⟨N * (p + 1) ^ 2, h4.trans ?_, dvd_mul_right _ _, ?_⟩
  · simpa only [one_mul] using Nat.mul_le_mul_right ((p + 1) ^ 2) (show 1 ≤ N from hN)
  · intro hm
    obtain h | h := hp.dvd_mul.mp hm
    · exact hpN h
    · have h' := Nat.dvd_sub (hp.dvd_of_dvd_pow h) (dvd_refl p)
      rw [Nat.add_sub_cancel_left] at h'
      exact hp.not_dvd_one h'

private theorem complex_fullLevel_nonempty (M : ℕ) [NeZero M] :
    Nonempty (fullLevelScheme ℂ M) := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ M
  let η := hζ.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : ℂˣ) : ℂ) M := by
    change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity M ℂ) : ℂˣ) : ℂ) M
    rwa [hζ.val_toRootsOfUnity_coe]
  exact ⟨cuspMarkPoint ℂ M η hη (Nat.cast_ne_zero.mpr (NeZero.ne M))⟩

/-- The auxiliary level for a fixed complex presentation. It uses the original
level whenever that level is at least four. -/
def complexPresentationLevel (N : ℕ) : ℕ := if N ≤ 2 then 4 else if N = 3 then 9 else N

theorem four_le_complexPresentationLevel (N : ℕ) : 4 ≤ complexPresentationLevel N := by
  unfold complexPresentationLevel
  split
  · decide
  · split <;> omega

instance (N : ℕ) : NeZero (complexPresentationLevel N) :=
  ⟨by have := four_le_complexPresentationLevel N; omega⟩

theorem dvd_complexPresentationLevel {N : ℕ} (hN : 0 < N) : N ∣ complexPresentationLevel N := by
  unfold complexPresentationLevel
  split
  · have h : N = 1 ∨ N = 2 := by omega
    rcases h with rfl | rfl <;> decide
  · split
    · subst N
      decide
    · exact dvd_rfl

private theorem tame_complexPresentationLevel {p N : ℕ} [Fact p.Prime]
    (hN : 0 < N) (hn : N ≠ 1) (hpN : ¬ p ∣ N) : ¬ p ∣ complexPresentationLevel N := by
  unfold complexPresentationLevel
  split
  · have h : N = 2 := by omega
    subst N
    change ¬ p ∣ 2 ^ 2
    exact fun h ↦ hpN ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  · split
    · subst N
      change ¬ p ∣ 3 ^ 2
      exact fun h ↦ hpN ((Fact.out : p.Prime).dvd_of_dvd_pow h)
    · exact hpN

/-- A point of the full-level scheme at the fixed presentation level. The
choice depends only on the original level. -/
def fixedComplexPrincipalPoint (N : ℕ) : fullLevelScheme ℂ (complexPresentationLevel N) :=
  (complex_fullLevel_nonempty _).some

/-- The complex quotient field with a fixed presentation at every original level. -/
abbrev fixedComplexCongruenceField (N : ℕ) (Γ : Subgroup SL(2, ℤ)) :=
  complexCongruenceField (four_le_complexPresentationLevel N) (fixedComplexPrincipalPoint N) Γ

/-- All good primes give their complex bound on the same field at the original level. -/
theorem theorem12_fixed_complex_of_principal {p N : ℕ} [Fact p.Prime]
    (hprincipal : ComplexPrincipalBound p) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (hpN : ¬ p ∣ N) :
    gonalityCoefficient p * modularIndex Γ ≤ (gonality ℂ (fixedComplexCongruenceField N Γ) : ℚ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ hpN (h ▸ dvd_zero p)
  let h4 := four_le_complexPresentationLevel N
  let z := fixedComplexPrincipalPoint N
  by_cases hn : N = 1
  · have hΓtop : Γ = ⊤ := by
      apply top_unique
      rwa [hn, CongruenceSubgroup.Gamma_one_top] at hΓ
    have hD : modularIndex Γ ≤ 60 := by simp [modularIndex, hΓtop]
    exact rational_bound_of_nat
      (complexCongruence_bound_of_index_le_sixty h4 z Γ (Fact.out : p.Prime) hD)
  · exact theorem12_complex_of_principal hprincipal h4
      (tame_complexPresentationLevel hN hn hpN) z Γ
      ((gamma_le_of_dvd (dvd_complexPresentationLevel hN)).trans hΓ)

/-- The fixed complex quotient and the geometric reduction at the specified good
prime satisfy the same lower bound. -/
theorem theorem12_fixed_complex_and_geometric_of_principal {p N : ℕ} [Fact p.Prime]
    (hprincipal : ComplexPrincipalBound p) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (hN : 0 < N) (hpN : ¬ p ∣ N) :
    gonalityCoefficient p * modularIndex Γ ≤ (gonality ℂ (fixedComplexCongruenceField N Γ) : ℚ) ∧
      gonalityCoefficient p * modularIndex Γ ≤
        (gonality Fpbar[p] (reducedCongruenceField p N hN hpN Γ) : ℚ) :=
  ⟨theorem12_fixed_complex_of_principal hprincipal Γ hΓ hpN,
    theorem12_geometricReduction p N hN hpN Γ hΓ⟩

/-- At any original level and good prime, both bounds hold in a common fine tame
presentation. The preceding theorem applies to every such presentation. -/
theorem theorem12_complex_and_geometric_of_principal {p N : ℕ} [Fact p.Prime]
    (hprincipal : ComplexPrincipalBound p) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (hpN : ¬ p ∣ N) :
    ∃ (M : ℕ) (_ : NeZero M) (h4 : 4 ≤ M),
      N ∣ M ∧ ¬ p ∣ M ∧
      ∃ (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M),
        gonalityCoefficient p * modularIndex Γ ≤
            (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
          gonalityCoefficient p * modularIndex Γ ≤
            (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ hpN (h ▸ dvd_zero p)
  obtain ⟨M, h4, hNM, hpM⟩ := exists_fine_tame_multiple hN hpN
  let _ : NeZero M := ⟨by omega⟩
  obtain ⟨z⟩ := complex_fullLevel_nonempty M
  obtain ⟨T⟩ := geometricMark_nonempty (p := p) (M := M) (by omega) hpM
  exact ⟨M, inferInstance, h4, hNM, hpM, z, T,
    theorem12_all_presentations_of_principal hprincipal Γ hΓ hNM h4 hpM z T⟩

private theorem gonalityCoefficient_small {p : ℕ} (hp : p = 2 ∨ p = 3) :
    gonalityCoefficient p = 1 / 60 := by
  rcases hp with rfl | rfl <;> norm_num [gonalityCoefficient]

private theorem gonalityCoefficient_small_mul {p : ℕ} (hp : p = 2 ∨ p = 3) (D : ℕ) :
    gonalityCoefficient p * D = (D : ℚ) / 60 := by
  rw [gonalityCoefficient_small hp]
  ring

/-- With a specified good prime 2 or 3, both bounds are (D_Gamma/60) in
every common fine presentation prime to that prime. -/
theorem theorem12_div_sixty_all_presentations_of_principal {p N M : ℕ} [Fact p.Prime]
    [NeZero M] (hprincipal : ComplexPrincipalBound p) (hp : p = 2 ∨ p = 3)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ)
    (hNM : N ∣ M) (h4 : 4 ≤ M) (hpM : ¬ p ∣ M)
    (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M) :
    (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
      (modularIndex Γ : ℚ) / 60 ≤
        (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) := by
  have h := theorem12_all_presentations_of_principal hprincipal Γ hΓ hNM h4 hpM z T
  simpa only [gonalityCoefficient_small_mul hp] using h

private theorem exists_small_good_prime {N : ℕ} (h6 : ¬ 6 ∣ N) :
    ∃ p : ℕ, p.Prime ∧ (p = 2 ∨ p = 3) ∧ ¬ p ∣ N := by
  by_cases h2 : 2 ∣ N
  · have h3 : ¬ 3 ∣ N := fun h3 ↦
      h6 ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3)
    exact ⟨3, Nat.prime_three, Or.inr rfl, h3⟩
  · exact ⟨2, Nat.prime_two, Or.inl rfl, h2⟩

/-- The (D_Gamma/60) bound on the same fixed complex field when six does
not divide the original level. -/
theorem theorem12_fixed_complex_div_sixty_of_principal {N : ℕ}
    (hprincipal₂ : ComplexPrincipalBound 2) (hprincipal₃ : ComplexPrincipalBound 3)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (h6 : ¬ 6 ∣ N) :
    (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (fixedComplexCongruenceField N Γ) : ℚ) := by
  obtain ⟨p, hprime, hp, hpN⟩ := exists_small_good_prime h6
  let _ : Fact p.Prime := ⟨hprime⟩
  have hprincipal : ComplexPrincipalBound p := hp.elim
    (fun h ↦ h.symm ▸ hprincipal₂) (fun h ↦ h.symm ▸ hprincipal₃)
  simpa only [gonalityCoefficient_small_mul hp] using
    theorem12_fixed_complex_of_principal hprincipal Γ hΓ hpN

/-- The (D_Gamma/60) complex bound on every fine presentation to which one
of the two small good primes applies. The quotient field needs no prime parameter. -/
theorem theorem12_complex_div_sixty_all_presentations_of_principal {M : ℕ} [NeZero M]
    (hprincipal₂ : ComplexPrincipalBound 2) (hprincipal₃ : ComplexPrincipalBound 3)
    (h4 : 4 ≤ M) (h6M : ¬ 6 ∣ M) (z : fullLevelScheme ℂ M)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) := by
  obtain ⟨p, hprime, hp, hpM⟩ := exists_small_good_prime h6M
  let _ : Fact p.Prime := ⟨hprime⟩
  have hprincipal : ComplexPrincipalBound p := hp.elim
    (fun h ↦ h.symm ▸ hprincipal₂) (fun h ↦ h.symm ▸ hprincipal₃)
  simpa only [gonalityCoefficient_small_mul hp] using
    theorem12_complex_of_principal hprincipal h4 hpM z Γ hΓ

/-- If six does not divide the original level, a single good prime supplies the
(D_Gamma/60) bound in both characteristics and in a common tame presentation. -/
theorem theorem12_div_sixty_of_principal {N : ℕ}
    (hprincipal₂ : ComplexPrincipalBound 2) (hprincipal₃ : ComplexPrincipalBound 3)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ)
    (h6 : ¬ 6 ∣ N) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (M : ℕ) (_ : NeZero M) (h4 : 4 ≤ M),
      (p = 2 ∨ p = 3) ∧ N ∣ M ∧ ¬ p ∣ M ∧
      ∃ (z : fullLevelScheme ℂ M) (T : Mark Fpbar[p] p M),
        (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) ∧
          (modularIndex Γ : ℚ) / 60 ≤
            (gonality Fpbar[p] (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) := by
  obtain ⟨p, hprime, hp, hpN⟩ := exists_small_good_prime h6
  let _ : Fact p.Prime := ⟨hprime⟩
  have hprincipal : ComplexPrincipalBound p := hp.elim
    (fun h ↦ h.symm ▸ hprincipal₂) (fun h ↦ h.symm ▸ hprincipal₃)
  obtain ⟨M, _, h4, hNM, hpM, z, T, h⟩ :=
    theorem12_complex_and_geometric_of_principal hprincipal Γ hΓ hpN
  exact ⟨p, inferInstance, M, inferInstance, h4, hp, hNM, hpM, z, T,
    by simpa only [gonalityCoefficient_small_mul hp] using h⟩

/-- If six does not divide the original level, the complex bound is (D_Gamma/60).
The chosen good prime supplies a tame presentation and does not enter the complex field. -/
theorem theorem12_complex_div_sixty_of_principal {N : ℕ}
    (hprincipal₂ : ComplexPrincipalBound 2) (hprincipal₃ : ComplexPrincipalBound 3)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ)
    (h6 : ¬ 6 ∣ N) :
    ∃ (M : ℕ) (_ : NeZero M) (h4 : 4 ≤ M),
      N ∣ M ∧ ∃ z : fullLevelScheme ℂ M,
        (modularIndex Γ : ℚ) / 60 ≤ (gonality ℂ (complexCongruenceField h4 z Γ) : ℚ) := by
  obtain ⟨p, _, M, _, h4, _, hNM, _, z, _, h, _⟩ :=
    theorem12_div_sixty_of_principal hprincipal₂ hprincipal₃ Γ hΓ h6
  exact ⟨M, inferInstance, h4, hNM, z, h⟩

#print axioms theorem12_complex_of_principal
#print axioms theorem12_all_presentations_of_principal
#print axioms theorem12_fixed_complex_of_principal
#print axioms theorem12_fixed_complex_and_geometric_of_principal
#print axioms theorem12_complex_and_geometric_of_principal
#print axioms theorem12_div_sixty_all_presentations_of_principal
#print axioms theorem12_complex_div_sixty_all_presentations_of_principal
#print axioms theorem12_fixed_complex_div_sixty_of_principal
#print axioms theorem12_div_sixty_of_principal
#print axioms theorem12_complex_div_sixty_of_principal

end
end Theorem12
