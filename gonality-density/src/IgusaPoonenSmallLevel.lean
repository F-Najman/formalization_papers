import IgusaAllTameTheorem75

/-! # The small prime-power cases of Remark 7.7(d) -/

open AlgebraicGeometry TauCeti IgusaAllTame IgusaGonality
open scoped MatrixGroups

namespace IgusaPoonen

/-- At tame level one and Igusa level at most 25, the sign condition bounds the
subgroup index by eleven. -/
theorem index_le_eleven_pureIgusa {p e : ℕ} (hp : p.Prime) (hpe : p ^ e ≤ 25)
    (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H) :
    H.index ≤ 11 := by
  let : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Subsingleton SL(2, ZMod 1) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  have hc : Nat.card (LevelGroup p e 1) = (p^e).totient := by
    have hc₁ : Nat.card SL(2, ZMod 1) = 1 := Nat.card_unique
    rw [Nat.card_prod, hc₁, mul_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hi := H.index_mul_card
  have hi₀ : H.index ≤ Nat.card (LevelGroup p e 1) := Nat.le_of_dvd Nat.card_pos ⟨_, hi.symm⟩
  by_cases hsmall : p^e ≤ 2
  · exact hi₀.trans (hc.le.trans ((Nat.totient_le _).trans (hsmall.trans (by decide))))
  have hne : diagonalSign p e 1 ≠ 1 := by
    intro he
    have hn : (-1 : ZMod (p^e)) = 1 := by
      simpa using congrArg (fun x : LevelGroup p e 1 => (x.1 : ZMod (p^e))) he
    rcases ZMod.neg_one_eq_one_iff.mp hn with h | h <;> omega
  let z : H := ⟨diagonalSign p e 1, hH⟩
  let : Nontrivial H := ⟨⟨z, 1, fun h => hne (congrArg Subtype.val h)⟩⟩
  have hz : 2 ≤ Nat.card H := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have ht : (p^e).totient ≤ 23 := by
    by_cases h : p^e ≤ 23
    · exact (Nat.totient_le _).trans h
    · have h' : p^e = 24 ∨ p^e = 25 := by omega
      rcases h' with h' | h' <;> rw [h'] <;> decide
  have hh : 2 * H.index ≤ 23 := by
    rw [← hc] at ht
    rw [mul_comm 2]
    exact (Nat.mul_le_mul_left H.index hz).trans (hi.le.trans ht)
  omega

/-- Poonen's strict lower bound on the actual pure Igusa quotient in the
small prime-power cases, obtained from its positive gonality. -/
theorem pureIgusa_gonality_bound_of_pow_le_25 {k : Type} [Field k] [IsAlgClosed k]
    {p e : ℕ} [Fact p.Prime] [CharP k p] (hpe : p ^ e ≤ 25)
    (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H) :
    H.index < 12 *
      gonality k (modularQuotient k p 1 (by decide) (Nat.not_dvd_of_pos_of_lt (by decide) (Fact.out : p.Prime).one_lt)
        e H).toScheme.functionField := by
  have h := index_le_eleven_pureIgusa Fact.out hpe H hH
  exact h.trans_lt ((show 11 < 12 by decide).trans_le
    (Nat.le_mul_of_pos_right _ (gonality_pos Scheme.IsCurveOver.isFunctionField)))

#print axioms index_le_eleven_pureIgusa
#print axioms pureIgusa_gonality_bound_of_pow_le_25

end IgusaPoonen
