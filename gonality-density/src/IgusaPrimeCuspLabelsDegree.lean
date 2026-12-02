import IgusaPrimeCuspLabels
import IgusaModularJCusps
import IgusaTameGenusPoleDegree

/-! # Summing the prime-level Tate cusp bounds -/
open TauCeti IgusaGonality IgusaMarkedTower IgusaModularDegree
open IgusaTameGenus IgusaTameCusp IgusaPrimeCuspLabels
open scoped MatrixGroups IntermediateField

namespace IgusaPrimeCuspLabels
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (T : Mark K p N)

local notation "F" => T.base.functionField

variable (P₀ : Place K T.base.functionField) (z : T.base.functionFieldˣ)
    (hP₀ : P₀.ord (tameJ T) < 0)
    (hfix : P₀.map (T.tameFieldAction (Theorem12.tameComponent_stable T) (unipotentElement (1 : ZMod N))) = P₀)
    (hintegral : ∀ P : Place K T.base.functionField, 0 ≤ P.ord (tameJ T) → 0 ≤ P.ord (z : T.base.functionField))
    (hzero : ∀ g : LevelGroup p 0 N, (bottomRow g).1 = 0 →
      0 ≤ (cuspTranslate T P₀ g).ord (z : T.base.functionField))
    (hrow : ∀ g : LevelGroup p 0 N, 0 < (bottomRow g).1.val → (bottomRow g).1.val ≤ N / 2 →
      -(cuspTranslate T P₀ g).ord (z : T.base.functionField) ≤ (cuspPoleBound N (bottomRow g).1.val (bottomRow g).2.val : ℤ))

include hP₀ hfix hintegral hzero hrow in
/-- Each pole gets an injective normalized bottom-row label, so the Tate pointwise
estimates sum to the prime-level pole budget. -/
theorem degree_poles_le_budget (hodd : N % 2 = 1) :
    Divisor.degree (Divisor.poles T.base_oneVariable z) ≤ (primePoleBudget N : ℤ) := by
  classical
  let S := (Divisor.poles T.base_oneVariable z).support
  have hw (P : Place K F) (hp : P ∈ S) :
      ∃ g : LevelGroup p 0 N, cuspTranslate T P₀ g = P ∧
        0 < (bottomRow g).1.val ∧ (bottomRow g).1.val ≤ N / 2 := by
    have hz : P.ord (z : F) < 0 := (Divisor.mem_support_poles_iff T.base_oneVariable).mp hp
    have hj : P.ord (tameJ T) < 0 := by
      by_contra! h
      exact hz.not_ge (hintegral P h)
    obtain ⟨a, ha⟩ := tameJ_poles_change_of_marking T P₀ P hP₀ hj
    let g := a⁻¹
    have hg : cuspTranslate T P₀ g = P := by
      unfold cuspTranslate g
      rw [map_inv]
      exact ha
    have hn : (bottomRow g).1 ≠ 0 := by
      intro hc
      exact hz.not_ge (hg ▸ hzero g hc)
    obtain ⟨b, hb, hpos, hle⟩ := exists_normalized_cuspTranslate T P₀ g hn
    exact ⟨b, hb.trans hg, hpos, hle⟩
  let g (P : Place K F) : LevelGroup p 0 N := if hp : P ∈ S then (hw P hp).choose else 1
  have hg (P : Place K F) (hp : P ∈ S) :
      cuspTranslate T P₀ (g P) = P ∧
        0 < (bottomRow (g P)).1.val ∧ (bottomRow (g P)).1.val ≤ N / 2 := by
    simpa only [g, dite_eq_left hp] using (hw P hp).choose_spec
  let label (P : Place K F) := ((bottomRow (g P)).1.val - 1, (bottomRow (g P)).2.val)
  apply degree_poles_le_primePoleBudget T.base_oneVariable z hodd label
  · intro P hP Q hQ he
    obtain ⟨hP', hp, _⟩ := hg P hP
    obtain ⟨hQ', hq, _⟩ := hg Q hQ
    have hrow' : bottomRow (g P) = bottomRow (g Q) := by
      apply Prod.ext
      · apply ZMod.val_injective N
        have h := congrArg Prod.fst he
        change (bottomRow (g P)).1.val - 1 = (bottomRow (g Q)).1.val - 1 at h
        omega
      · exact ZMod.val_injective N (congrArg Prod.snd he)
    exact hP'.symm.trans ((cuspTranslate_eq_of_bottomRow_eq T P₀ hfix _ _ hrow').trans hQ')
  · intro P hP
    obtain ⟨_, hp, hle⟩ := hg P hP
    exact ⟨by change (bottomRow (g P)).1.val - 1 < N / 2; omega, ZMod.val_lt _⟩
  · intro P hP
    obtain ⟨hP', hp, hle⟩ := hg P hP
    have hs := hrow (g P) hp hle
    rw [hP'] at hs
    have h : (bottomRow (g P)).1.val - 1 + 1 = (bottomRow (g P)).1.val := by omega
    simpa only [label, h] using hs

include hP₀ hfix hintegral hzero hrow in
/-- For a prime tame level at least seven, the checked cusp sum proves the strict
gonality estimate once the modular function has a pole and the stated local bounds. -/
theorem twentyFour_mul_gonality_lt (hprime : N.Prime) (hN : 7 ≤ N)
    (hex : ∃ P : Place K F, P.ord (z : F) < 0) :
    24 * gonality K F < principalIndex N := by
  obtain ⟨P, hP⟩ := hex
  have hz : Transcendental K (z : F) := P.transcendental_of_ord_ne_zero hP.ne
  have hodd : N % 2 = 1 := by
    obtain ⟨m, hm⟩ := hprime.odd_of_ne_two (by omega)
    omega
  have hd := degree_poles_le_budget T P₀ z hP₀ hfix hintegral hzero hrow hodd
  rw [Divisor.degree_poles T.base_oneVariable z hz] at hd
  have hb : Module.finrank K⟮(z : F)⟯ F ≤ primePoleBudget N := by exact_mod_cast hd
  exact (Nat.mul_le_mul_left 24 ((gonality_le_finrank_adjoin hz).trans hb)).trans_lt
    (twentyFour_mul_primePoleBudget_lt_principalIndex hprime hN)

#print axioms degree_poles_le_budget
#print axioms twentyFour_mul_gonality_lt

end
end IgusaPrimeCuspLabels
