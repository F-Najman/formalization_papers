import IgusaPoonenSmallLevel
import IgusaGeometricQuotients

/-! # The strict pure-Igusa quotient bound at every binary exponent -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve
open scoped MatrixGroups

namespace IgusaPoonen
noncomputable section

private theorem index_dvd_two_pow (n : ℕ) (H : Subgroup (LevelGroup 2 (n+1) 1)) :
    H.index ∣ 2^n := by
  let : Subsingleton SL(2, ZMod 1) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  have hc : Nat.card (LevelGroup 2 (n+1) 1) = 2^n := by
    change Nat.card ((ZMod (2^(n+1)))ˣ × SL(2, ZMod 1)) = _
    rw [Nat.card_prod, show Nat.card SL(2,ZMod 1) = 1 from Nat.card_unique, mul_one,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  exact hc ▸ H.index_dvd_card

variable (K : Type) [Field K] [IsAlgClosed K] [CharP K 2]

/-- At retained level one in characteristic two the Hesse level-three presentation proves
the paper's strict bound for every sign-containing subgroup and every exponent. -/
theorem pureIgusa_gonality_bound_binary (e : ℕ) (H : Subgroup (LevelGroup 2 e 1))
    (hH : diagonalSign 2 e 1 ∈ H) : H.index < 12 *
      gonality K (modularQuotient K 2 1 (by decide) (by decide) e H).toScheme.functionField := by
  cases e with
  | zero => exact pureIgusa_gonality_bound_of_pow_le_25 (by decide) H hH
  | succ n =>
    let U : Mark K 2 3 := presentationMark K 2 3 (by decide) (by decide)
    let T : Mark K 2 5 := presentationMark K 2 1 (by decide) (by decide)
    let h₃ : 1 ∣ 3 := one_dvd _
    let h₅ : 1 ∣ 5 := one_dvd _
    let J := H.comap (tameReduction 2 (n+1) h₃)
    have hJ := (diagonalSign_mem_comap_tameReduction h₃ H).mpr hH
    have hu := Mark.binary_three_uniform_bound U n J hJ
    have he := (IgusaAuxiliaryCommon.positive_pulledBack_comparison T U h₅ h₃
      (by decide) (by decide) n H).some.gonality_eq
    have hb : H.index ≤ 12 * gonality K (modularQuotient K 2 1 (by decide) (by decide) (n+1) H).toScheme.functionField := by
      change H.index ≤ 12 * gonality K (quotientCurve T h₅ (n+1) H).toScheme.functionField
      rw [(quotientCurveFunctionField T h₅ (n+1) H).gonality_eq]
      change H.index ≤ 12 * gonality K (T.jointFixed (Theorem12.tameComponent_stable T) n _)
      rw [he]
      exact (tameReduction_index_comap h₃ H) ▸ hu
    apply lt_of_le_of_ne hb
    intro hh
    have hdiv : 3 ∣ H.index := hh ▸ dvd_mul_of_dvd_left (by decide : 3 ∣ 12) _
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (hdiv.trans (index_dvd_two_pow n H)))

#print axioms pureIgusa_gonality_bound_binary
end
end IgusaPoonen
