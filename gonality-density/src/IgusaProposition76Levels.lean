import IgusaEightHalving
import IgusaGammaOneGonality
import IgusaPrincipalGonalityCases
import IgusaTameQuotientDegreeZero

/-! # Verified tame levels and a reduction of the remaining cases of Proposition 7.6 -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower IgusaAuxiliaryDescent
open scoped IntermediateField

namespace IgusaAllTame
noncomputable section

private theorem seed_divisor (N : ℕ) (hN : 5 ≤ N) :
    ∃ d, d ∣ N ∧ (d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ (d.Prime ∧ 7 ≤ d)) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N.Prime
    · refine ⟨N,dvd_refl N,?_⟩
      by_cases h7 : 7 ≤ N
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,h7⟩)))
      · omega
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp h
    by_cases h5a : 5 ≤ a
    · obtain ⟨d,hd,hs⟩ := ih a ha h5a
      exact ⟨d,hd.trans (hab ▸ dvd_mul_right a b),hs⟩
    by_cases h5b : 5 ≤ b
    · obtain ⟨d,hd,hs⟩ := ih b hb h5b
      exact ⟨d,hd.trans (hab ▸ dvd_mul_left b a),hs⟩
    have ha' : a ≤ 4 := by omega
    have hb' : b ≤ 4 := by omega
    subst N
    interval_cases a <;> interval_cases b <;> norm_num at * <;>
      first | exact ⟨6,by decide,by decide⟩ | exact ⟨8,by decide,by decide⟩ | exact ⟨9,by decide,by decide⟩

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [Fact p.Prime] [CharP K p]

theorem tame_upper_of_known_dvd [NeZero N] (T : Mark K p N)
    (h : 4 ∣ N ∨ 5 ∣ N ∨ 7 ∣ N ∨ 9 ∣ N) :
    24 * gonality K T.base.functionField ≤ principalIndex N := by
  rcases h with h | h | h | h
  · exact tame_upper_of_four_dvd T h
  · exact (tame_strict_of_five_dvd T h).le
  · exact IgusaGammaOne.tame_upper_of_seven_dvd T h
  · exact (IgusaGammaOne.tame_strict_of_nine_dvd T h).le

theorem tame_strict_of_known_dvd [NeZero N] (T : Mark K p N) (h : 5 ∣ N ∨ 8 ∣ N ∨ 9 ∣ N) :
    24 * gonality K T.base.functionField < principalIndex N := by
  rcases h with h | h | h
  · exact tame_strict_of_five_dvd T h
  · exact IgusaEightHalving.tame_strict_of_eight_dvd T h
  · exact IgusaGammaOne.tame_strict_of_nine_dvd T h

/-- After the checked base cases, strict tame bounds at six and at primes at least seven
suffice for every level appearing in the strict part of Proposition 7.6. -/
theorem tame_strict_of_six_and_primes [NeZero N] (T : Mark K p N) (hN : 5 ≤ N)
    (h6 : ∀ U : Mark K p 6, 24 * gonality K U.base.functionField < principalIndex 6)
    (hprime : ∀ (ℓ : ℕ) [NeZero ℓ], ℓ.Prime → 7 ≤ ℓ → ∀ U : Mark K p ℓ,
      24 * gonality K U.base.functionField < principalIndex ℓ) :
    24 * gonality K T.base.functionField < principalIndex N := by
  obtain ⟨d,hd,hs⟩ := seed_divisor N hN
  rcases hs with rfl | rfl | rfl | rfl | ⟨hp,h7⟩
  · exact tame_strict_of_five_dvd T hd
  · exact tame_strict_upper_of_refinement T hd (tame_of_dvd T hd) (by decide) (h6 _)
  · exact IgusaEightHalving.tame_strict_of_eight_dvd T hd
  · exact IgusaGammaOne.tame_strict_of_nine_dvd T hd
  · let : NeZero d := ⟨hp.ne_zero⟩
    exact tame_strict_upper_of_refinement T hd (tame_of_dvd T hd) (by omega) (hprime d hp h7 _)

/-- For the equality of gonalities and the quotient bound, level seven is already settled.
Only level six and prime levels at least eleven are required as inputs. -/
theorem tame_upper_of_six_and_primes_ge_eleven [NeZero N] (T : Mark K p N) (hN : 4 ≤ N)
    (h6 : ∀ U : Mark K p 6, 24 * gonality K U.base.functionField ≤ principalIndex 6)
    (hprime : ∀ (ℓ : ℕ) [NeZero ℓ], ℓ.Prime → 11 ≤ ℓ → ∀ U : Mark K p ℓ,
      24 * gonality K U.base.functionField ≤ principalIndex ℓ) :
    24 * gonality K T.base.functionField ≤ principalIndex N := by
  by_cases h4 : N = 4
  · exact tame_upper_of_four_dvd T (by rw [h4])
  obtain ⟨d,hd,hs⟩ := seed_divisor N (by omega)
  rcases hs with rfl | rfl | rfl | rfl | ⟨hp,h7⟩
  · exact (tame_strict_of_five_dvd T hd).le
  · exact tame_upper_of_refinement T hd (tame_of_dvd T hd) (by decide) (h6 _)
  · exact (IgusaEightHalving.tame_strict_of_eight_dvd T hd).le
  · exact (IgusaGammaOne.tame_strict_of_nine_dvd T hd).le
  · by_cases h : d = 7
    · exact IgusaGammaOne.tame_upper_of_seven_dvd T (h ▸ hd)
    have h11 : 11 ≤ d := by
      by_contra! h'
      interval_cases d <;> contradiction
    let : NeZero d := ⟨hp.ne_zero⟩
    exact tame_upper_of_refinement T hd (tame_of_dvd T hd) (by omega) (hprime d hp h11 _)

theorem proposition_7_6_a_known_levels [NeZero N] (T : Mark K p N)
    (h : 4 ∣ N ∨ 5 ∣ N ∨ 7 ∣ N ∨ 9 ∣ N) (n : ℕ) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField :=
  marked_gonality_eq_of_tame_bound T (tame_upper_of_known_dvd T h) n

theorem proposition_7_6_a_minimizers_known_levels [NeZero N] (T : Mark K p N)
    (h : 5 ∣ N ∨ 8 ∣ N ∨ 9 ∣ N) (n : ℕ) {z : (T.positive n).functionField}
    (hz : Module.finrank K⟮z⟯ (T.positive n).functionField = gonality K (T.positive n).functionField) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom :=
  marked_minimizer_descends_of_tame_strict T (tame_strict_of_known_dvd T h) n hz

theorem proposition_7_6_b_known_levels (hN : 0 < N) (ht : ¬ p ∣ N)
    (h : 4 ∣ N ∨ 5 ∣ N ∨ 7 ∣ N ∨ 9 ∣ N) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) :
    presentationBaseGonality K p hN ht * H.index ≤
      principalIndex N * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField := by
  have h4 : 4 ≤ N := by
    rcases h with h | h | h | h <;> have := Nat.le_of_dvd hN h <;> omega
  have hm : presentationLevel p N = N := by simp [presentationLevel, show 3 ≤ N by omega]
  let : NeZero (presentationLevel p N) := ⟨by rw [hm]; exact hN.ne'⟩
  apply proposition_7_6_b K p hN ht h4 e H hH
  rw [← congrArg principalIndex hm]
  apply tame_upper_of_known_dvd (presentationMark K p N hN ht)
  simpa only [hm] using h

#print axioms tame_upper_of_six_and_primes_ge_eleven
#print axioms tame_strict_of_six_and_primes
#print axioms proposition_7_6_a_known_levels
#print axioms proposition_7_6_a_minimizers_known_levels
#print axioms proposition_7_6_b_known_levels
end
end IgusaAllTame
