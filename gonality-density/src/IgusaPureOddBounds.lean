import IgusaPureQuotientBound
import IgusaSchweizer

/-! # The pure Igusa bound at odd primes reduces to the first exponent -/
open TauCeti IgusaGonality IgusaAllTame IgusaAuxiliaryCurve IgusaSchweizer
namespace IgusaPoonen
noncomputable section

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]

/-- Each positive transition either already satisfies the strict bound or
multiplies both gonality and the sign quotient index by p. -/
theorem pure_step_bound_or_scaling (n : ℕ) (hp : 2 < p) :
    (signs p (n+2) 1).index < 12 * pureGonality K p (n+2) ∨
    ((signs p (n+2) 1).index = p * (signs p (n+1) 1).index ∧
      pureGonality K p (n+2) = p * pureGonality K p (n+1)) := by
  have hp' := (Fact.out : p.Prime)
  have hr : 2 < p^(n+1) := hp.trans_le (Nat.le_self_pow (by omega) _)
  have hr' : 2 < p^(n+2) := hp.trans_le (Nat.le_self_pow (by omega) _)
  have hd := twice_pureSigns_index hr
  have hd' := twice_pureSigns_index hr'
  rw [Nat.totient_prime_pow_succ hp'] at hd
  rw [show n+2 = (n+1)+1 by rfl, Nat.totient_prime_pow_succ hp'] at hd'
  rcases pureIgusa_gonality_dichotomy K p n hr with h | h
  · have H : (signs p (n+2) 1).index = p * (signs p (n+1) 1).index := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [hd', mul_left_comm 2 p, hd, pow_succ]
      ring
    exact Or.inr ⟨H,h⟩
  · have hlt : 2 * (p^(n+1) * (p-1)) < (p-1) * p^(2*(n+1)) := by
      have hh := Nat.mul_lt_mul_of_pos_right hr (Nat.mul_pos (pow_pos hp'.pos (n+1)) (Nat.sub_pos_of_lt hp'.one_lt))
      convert hh using 1
      rw [two_mul, pow_add]
      ring
    change 2 * (signs p (n+2) 1).index = _ at hd'
    exact Or.inl (by omega)

/-- For odd p, Poonen’s strict quotient bound at every exponent follows from the
bound for the single pure sign quotient at exponent one. -/
theorem pureIgusa_gonality_bound_of_first (hp : 2 < p)
    (hfirst : (signs p 1 1).index < 12 * pureGonality K p 1)
    (e : ℕ) (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H) :
    H.index < 12 * pureQuotientGonality K p e H := by
  cases e with
  | zero => exact pureIgusa_gonality_bound_of_pow_le_25 (by simp) H hH
  | succ n =>
    have hsign (m : ℕ) : (signs p (m+1) 1).index < 12 * pureGonality K p (m+1) := by
      induction m with
      | zero => exact hfirst
      | succ m ih =>
        rcases pure_step_bound_or_scaling K m hp with h | ⟨hi,hg⟩
        · exact h
        · rw [hi,hg]
          simpa only [mul_left_comm p 12] using Nat.mul_lt_mul_of_pos_left ih (Fact.out : p.Prime).pos
    exact pure_bound_of_sign_bound K n (hp.trans_le (Nat.le_self_pow (by omega) _)) (hsign n) H hH

/-- Every sign-containing pure Igusa quotient has normalized gonality strictly
greater than 1/12 in characteristics at most 23, at every exponent. -/
theorem pureIgusa_gonality_bound_of_prime_le_23 (hp : p ≤ 23) (e : ℕ)
    (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H) :
    H.index < 12 * pureQuotientGonality K p e H := by
  by_cases h : p = 2
  · subst p
    exact pureIgusa_gonality_bound_binary K e H hH
  · apply pureIgusa_gonality_bound_of_first K (by have := (Fact.out : p.Prime).two_le; omega) _ e H hH
    exact pureIgusa_gonality_bound_of_pow_le_25 (by simpa using hp.trans (by decide : 23 ≤ 25))
      _ (Subgroup.mem_zpowers _)

#print axioms pureIgusa_gonality_bound_of_first
#print axioms pureIgusa_gonality_bound_of_prime_le_23
end
end IgusaPoonen
