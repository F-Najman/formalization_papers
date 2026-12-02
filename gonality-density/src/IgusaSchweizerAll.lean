import IgusaSchweizerRawEquations
import IgusaSchweizerGenericTate

/-! # Schweizer's recurrence on the pure Igusa tower -/
open TauCeti
namespace IgusaSchweizer
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- At the five remaining odd primes, the degree in the first Tate parameter
is small enough to rule out failure of scaling at exponent two. -/
private theorem first_step_input (hp : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23) :
    ∃ d, pureGonality K p 1 ≤ d ∧ 48*(p*d-1) < (p-1)*p^2 := by
  classical
  obtain ⟨r,s,hb,hE,hj,hP⟩ := exists_genericTateParameters K p (by omega)
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · refine ⟨2, pureGonality_le_of_tate_relation 11 r s 2 hb hj hP ?_, by decide⟩
    exact exists_tate11_relation (K := K) r s hb (WeierstrassCurve.nonsingular_tateNormalForm_zero _ (neg_ne_zero.mpr hb)) hP
  · refine ⟨3, pureGonality_le_of_tate_relation 13 r s 3 hb hj hP ?_, by decide⟩
    exact exists_tate13_relation (K := K) r s hb (WeierstrassCurve.nonsingular_tateNormalForm_zero _ (neg_ne_zero.mpr hb)) hP
  · refine ⟨5, pureGonality_le_of_tate_relation 17 r s 5 hb hj hP ?_, by decide⟩
    exact exists_tate17_relation (K := K) r s hb (WeierstrassCurve.nonsingular_tateNormalForm_zero _ (neg_ne_zero.mpr hb)) hP
  · refine ⟨6, pureGonality_le_of_tate_relation 19 r s 6 hb hj hP ?_, by decide⟩
    exact exists_tate19_relation (K := K) r s hb (WeierstrassCurve.nonsingular_tateNormalForm_zero _ (neg_ne_zero.mpr hb)) hP
  · refine ⟨9, pureGonality_le_of_tate_relation 23 r s 9 hb hj hP ?_, by decide⟩
    exact exists_tate23_relation (K := K) r s hb (WeierstrassCurve.nonsingular_tateNormalForm_zero _ (neg_ne_zero.mpr hb)) hP

/-- The recurrence cited in Remark 7.7(d), with exactly the four exceptional
upper levels from Schweizer's statement. -/
theorem pureIgusa_gonality_recurrence_all (e : ℕ) (he : 2 ≤ e)
    (hx : p^e ∉ ({4,8,9,25} : Finset ℕ)) :
    pureGonality K p e = p * pureGonality K p (e-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, e = n+2 := ⟨e-2,by omega⟩
  rw [show n+2-1 = n+1 by omega]
  by_cases h : 24 < p^(n+1)
  · exact pureIgusa_gonality_recurrence_of_large K p n h
  have hp := (Fact.out : p.Prime)
  have hl := hp.two_le
  have hu : p ≤ 24 := (Nat.le_self_pow (by omega : n+1 ≠ 0) p).trans (Nat.le_of_not_gt h)
  by_cases h₂ : p = 2
  · subst p
    apply pureIgusa_gonality_recurrence_char_two
    by_contra! hsmall
    interval_cases n <;> norm_num at hx
  by_cases h₃ : p = 3
  · subst p
    apply pureIgusa_gonality_recurrence_char_three
    by_contra! hsmall
    interval_cases n
    norm_num at hx
  by_cases h₇ : p = 7
  · subst p
    exact pureIgusa_gonality_recurrence_char_seven K n
  have hp5 : 5 ≤ p := by
    by_contra! hsmall
    interval_cases p <;> norm_num at *
  have hn : n = 0 := by
    by_contra hn
    have H := (Nat.pow_le_pow_left hp5 2).trans (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ n+1))
    norm_num at H
    omega
  subst n
  have hlist : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> norm_num at *
  obtain ⟨d,hg,hd⟩ := first_step_input K p hlist
  apply pureIgusa_gonality_recurrence_of_preceding_bound K p 0 (by simpa using show 2 < p by omega)
  have H := Nat.mul_le_mul_left 48 (Nat.sub_le_sub_right (Nat.mul_le_mul_left p hg) 1)
  exact H.trans_lt hd

#print axioms pureIgusa_gonality_recurrence_all
end
end IgusaSchweizer
