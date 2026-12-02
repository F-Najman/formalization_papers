import IgusaFirstPureQuotients
import IgusaPureOddBounds

/-! # The first-exponent pure Igusa bound via the unit involution -/
open TauCeti AlgebraicGeometry IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve
open IgusaModularDegree IgusaSchweizer
open scoped MatrixGroups IntermediateField

namespace IgusaMarkedTower.Mark
noncomputable section
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

/-- The first-exponent lower bound on the sign quotient in every odd characteristic. -/
theorem first_pure_weak (hp : 2 < p) : p - 1 ≤ 24 * gonality K (T.pureField 0) := by
  have hh := T.first_quotient_alternative (signs p 1 1) (Subgroup.mem_zpowers _)
  have hc := twice_pureSigns_index (p := p) (e := 1) (by simpa using hp)
  have hh' : 2 * (signs p 1 1).index = p-1 := hc.trans (by simp [Nat.totient_prime (Fact.out : p.Prime)])
  rcases hh with h | h
  · change (signs p 1 1).index ≤ gonality K (T.pureField 0) at h
    omega
  · exact h
end
end IgusaMarkedTower.Mark

namespace IgusaPoonen
noncomputable section
variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]

private theorem first_sign_weak (hp : 2 < p) :
    (signs p 1 1).index ≤ 12 * pureGonality K p 1 := by
  let _ : NeZero (presentationLevel p 1) := ⟨by have := four_le_presentationLevel_of_small (p := p) (by decide : 1 ≤ 2); omega⟩
  have h := (purePresentation K p).first_pure_weak hp
  rw [← pureGonality_eq K p 0] at h
  have hd := twice_pureSigns_index (p := p) (e := 1) (by simpa using hp)
  have hd' : 2 * (signs p 1 1).index = p-1 := hd.trans (by simp [Nat.totient_prime (Fact.out : p.Prime)])
  change p - 1 ≤ 24 * pureGonality K p 1 at h
  omega

/-- All pure quotients satisfy the weak bound, also at primes congruent to 1 mod 24. -/
theorem pureIgusa_gonality_weak (e : ℕ) (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H) :
    H.index ≤ 12 * pureQuotientGonality K p e H := by
  by_cases hp : p = 2
  · subst p
    exact (pureIgusa_gonality_bound_binary K e H hH).le
  have hp' : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  cases e with
  | zero => exact (pureIgusa_gonality_bound_of_pow_le_25 (by simp) H hH).le
  | succ n =>
    have hsign (m : ℕ) : (signs p (m+1) 1).index ≤ 12 * pureGonality K p (m+1) := by
      induction m with
      | zero => exact first_sign_weak K hp'
      | succ m ih =>
        rcases pure_step_bound_or_scaling K m hp' with h | ⟨hi,hg⟩
        · exact h.le
        · rw [hi,hg]
          simpa only [mul_left_comm p 12] using Nat.mul_le_mul_left p ih
    have hc := pure_quotient_ratio K n (hp'.trans_le (Nat.le_self_pow (by omega) _)) H hH
    have hs := Nat.mul_le_mul_right H.index (hsign n)
    have hpos := (signs p (n+1) 1).index_pos
    apply Nat.le_of_mul_le_mul_left _ hpos
    nlinarith

/-- Equality in the weak bound is possible only at indices divisible by 12. -/
theorem pureIgusa_gonality_bound_of_index (e : ℕ) (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H)
    (hi : ¬ 12 ∣ H.index) : H.index < 12 * pureQuotientGonality K p e H := by
  exact lt_of_le_of_ne (pureIgusa_gonality_weak K e H hH) fun h => hi ⟨_,h⟩

/-- At odd primes outside 1 mod 24 integrality makes the first-level bound strict;
the tower argument then gives Remark 7.7(d) for every exponent and subgroup. -/
theorem pureIgusa_gonality_bound_of_mod_ne_one (hp : 2 < p) (hm : p % 24 ≠ 1)
    (e : ℕ) (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H) :
    H.index < 12 * pureQuotientGonality K p e H := by
  apply pureIgusa_gonality_bound_of_first K hp _ e H hH
  have h := first_sign_weak K hp
  have hd := twice_pureSigns_index (p := p) (e := 1) (by simpa using hp)
  have hd' : 2 * (signs p 1 1).index = p-1 := hd.trans (by simp [Nat.totient_prime (Fact.out : p.Prime)])
  omega

#print axioms pureIgusa_gonality_bound_of_mod_ne_one
end
end IgusaPoonen
