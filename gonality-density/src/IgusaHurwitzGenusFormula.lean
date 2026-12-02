import IgusaHurwitzGenus
import IgusaAuxiliaryCommonMark
import IgusaLevelThreeGonality
import IgusaLevelFourMass

/-! # The common-refinement proof of the principal modular genus formula -/

open TauCeti IgusaMarkedTower IgusaGonality IgusaAuxiliaryDescent IgusaAuxiliaryModuli
open IgusaModularDegree
open scoped IntermediateField MatrixGroups

namespace IgusaAllTame

noncomputable section

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p]

private abbrev cuspGenusTerm (T : Mark K p N) : ℤ :=
  2 * (genus K T.base.functionField : ℤ) - 2 + principalCuspCount N

omit [Fact p.Prime] [CharP K p] in
private theorem cuspGenusTerm_three (T : Mark K p 3) :
    6 * cuspGenusTerm T = principalIndex 3 := by
  have hg := genus_eq_of_algEquiv (IgusaLevelThreeGonality.rationalBase T)
  rw [genus_ratFunc] at hg
  have hc := principalIndex_eq_level_mul_cuspCount 3
  rw [IgusaLevelThreeBinary.principalIndex_three] at hc ⊢
  change 6 * (2 * (genus K T.base.functionField : ℤ) - 2 + principalCuspCount 3) = 12
  rw [hg]
  omega

private theorem cuspGenusTerm_four (T : Mark K p 4) :
    6 * cuspGenusTerm T = principalIndex 4 := by
  have h2 : (2 : K) ≠ 0 := tame_of_dvd T (by decide : 2 ∣ 4)
  let : NeZero (2 : K) := ⟨h2⟩
  obtain ⟨S, g, hS, hg⟩ := IgusaLevelFour.exists_conicMark_orbit K T
  have hgon := IgusaLevelFour.base_gonality_of_translate K T g hS (hg ▸ mem_connectedComponent)
  obtain ⟨e⟩ := gonality_eq_one_iff.mp hgon
  have hgenus := genus_eq_of_algEquiv e
  rw [genus_ratFunc] at hgenus
  change 6 * (2 * (genus K T.base.functionField : ℤ) - 2 + principalCuspCount 4) =
    (principalIndex 4 : ℤ)
  rw [hgenus, principalCuspCount_four, principalIndex_four]
  decide

private theorem cuspGenusTerm_eq_of_seed (T : Mark K p N) {d : ℕ} [NeZero d]
    (hd : (d : K) ≠ 0) (h3d : 3 ≤ d)
    (hSeed : ∀ U : Mark K p d, 6 * cuspGenusTerm U = principalIndex d)
    (hInterior : FiniteJDifferentZero K p) :
    6 * cuspGenusTerm T = principalIndex N := by
  let hN : N ∣ N * d := dvd_mul_right _ _
  let hD : d ∣ N * d := dvd_mul_left _ _
  have hn := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos N) (NeZero.pos d)) hN
  obtain ⟨S, hS⟩ := IgusaAuxiliaryCommon.exists_reduceMark_eq T hN
    (by simpa only [Nat.cast_mul] using mul_ne_zero T.tame hd) (T.fine.trans hn)
  let b := Module.finrank (tamePullback S hD hd h3d).fieldRange S.base.functionField
  let a := Module.finrank (tamePullback S hN T.tame T.fine).fieldRange S.base.functionField
  have hDb : b * principalIndex d = principalIndex (N * d) :=
    tamePullback_degree_mul_index S hD hd h3d
  have hDa : a * principalIndex N = principalIndex (N * d) :=
    tamePullback_degree_mul_index S hN T.tame T.fine
  have hD0 : principalIndex (N * d) ≠ 0 := by
    have H := two_mul_principalIndex_eq_card_SL S.fine
    have hc : 0 < Nat.card SL(2, ZMod (N * d)) := Nat.card_pos
    omega
  have ha : a ≠ 0 := by
    intro h
    apply hD0
    rw [← hDa, h, zero_mul]
  have hB := tame_genus_cusp_expression_pullback S hD hd h3d (hInterior S hD hd h3d)
  change cuspGenusTerm S = (b : ℤ) * cuspGenusTerm (reduceMark S hD hd h3d) at hB
  have hA := tame_genus_cusp_expression_pullback S hN T.tame T.fine (hInterior S hN T.tame T.fine)
  change cuspGenusTerm S = (a : ℤ) * cuspGenusTerm (reduceMark S hN T.tame T.fine) at hA
  rw [hS] at hA
  have hgen : 6 * cuspGenusTerm S = principalIndex (N * d) := by
    rw [hB, ← mul_left_comm, hSeed]
    exact_mod_cast hDb
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  apply mul_left_cancel₀ ha'
  calc
    _ = 6 * cuspGenusTerm S := by rw [hA]; ring
    _ = _ := hgen.trans (by exact_mod_cast hDa.symm)

/-- The principal genus formula, obtained from the two rational anchor curves, for any
characteristic in which the full-level refinements are unramified at finite j. -/
theorem tame_genus_formula_of_interior_unramified (T : Mark K p N) (hInterior : FiniteJDifferentZero K p) :
    12 * genus K T.base.functionField + 6 * principalCuspCount N = 12 + principalIndex N := by
  have hgen : 6 * cuspGenusTerm T = principalIndex N := by
    by_cases hp : p = 3
    · subst p
      have h4 : ((4 : ℕ) : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K 3 4)).mpr (by decide)
      exact cuspGenusTerm_eq_of_seed T h4 (by decide) cuspGenusTerm_four hInterior
    · have h3 : ((3 : ℕ) : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p 3)).mpr
        (fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h))
      exact cuspGenusTerm_eq_of_seed T h3 (by decide) cuspGenusTerm_three hInterior
  change 6 * (2 * (genus K T.base.functionField : ℤ) - 2 + principalCuspCount N) =
    (principalIndex N : ℤ) at hgen
  exact_mod_cast (show 12 * (genus K T.base.functionField : ℤ) + 6 * principalCuspCount N =
    12 + principalIndex N by linarith only [hgen])

#print axioms tame_genus_formula_of_interior_unramified

end

end IgusaAllTame
