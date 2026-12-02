import IgusaTowerGonality
import Mathlib.Data.Finite.Perm

/-! # The special linear group at level three fixes every member of a two-element set -/
open scoped MatrixGroups
namespace IgusaLevelThreeSymmetry

/-- Transvections in characteristic three have cube one. Their images in a permutation
group on two letters also have square one, so SL₂ acts trivially. -/
theorem permutation_eq_one {C : Type*} (hc : Nat.card C = 2)
    (ρ : SL(2, ZMod 3) →* Equiv.Perm C) (g : SL(2, ZMod 3)) : ρ g = 1 := by
  let _ : Finite C := Nat.finite_of_card_ne_zero (hc ▸ (by decide : (2 : ℕ) ≠ 0))
  apply Matrix.SL2.transvection_induction (fun g => ρ g = 1) _ _ g
  · intro i j hij c
    let u : SL(2,ZMod 3) := Matrix.SpecialLinearGroup.transvection hij c
    have hc' : c+c+c = 0 := by
      calc
        c+c+c = (3 : ZMod 3)*c := by ring
        _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
    have h3 : u^3 = 1 := by
      simp only [u, pow_succ, pow_zero, one_mul, ← Matrix.SpecialLinearGroup.transvection_add, hc',
        Matrix.SpecialLinearGroup.transvection_coeff_zero]
    have hcard : Nat.card (Equiv.Perm C) = 2 := by rw [Nat.card_perm,hc]; decide
    have h2 : (ρ u)^2 = 1 := by simpa only [hcard] using (pow_card_eq_one' (x := ρ u))
    have h := congrArg ρ h3
    rw [map_pow, map_one, pow_succ, h2, one_mul] at h
    exact h
  · intro a b ha hb
    simp only [map_mul,ha,hb,one_mul]

end IgusaLevelThreeSymmetry
