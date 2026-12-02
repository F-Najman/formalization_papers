import IgusaAuxiliaryTameDescent
import IgusaLevelFourMass

/-! # Tame gonality bounds under refinement of the full modular marking -/
open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli
namespace IgusaAuxiliaryDescent
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p N M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] [NeZero M] (T : Mark K p M) (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3N : 3 ≤ N)

local notation "U" => reduceMark T hNM hN h3N
local notation "red" => tameReduction p 0 hNM

/-- The order of the tame congruence kernel is the ratio of the two principal indices. -/
theorem card_reductionKernel_mul_index {p N M : ℕ} (hNM : N ∣ M) (h3N : 3 ≤ N)
    (h3M : 3 ≤ M) [Fact p.Prime] :
    Nat.card (tameReduction p 0 hNM).ker * principalIndex N = principalIndex M := by
  have hh := Subgroup.card_ker_mul_card_of_surjective (tameReduction_surjective p 0 hNM)
  rw [card_igusa_level_group (p := p) (e := 0) Fact.out h3N,
    card_igusa_level_group (p := p) (e := 0) Fact.out h3M] at hh
  simp only [pow_zero, Nat.totient_one, one_mul] at hh
  nlinarith only [hh]

/-- Pulling a function to a fine refinement increases its degree by at most
the cardinality of the tame congruence kernel. -/
theorem gonality_le_kernel_mul :
    gonality K T.base.functionField ≤ Nat.card (red).ker * gonality K (U).base.functionField := by
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let A := (red).ker.map ρ
  let j := tamePullback T hNM hN h3N
  let : Finite A := Finite.of_surjective (ρ.subgroupMap (red).ker) (ρ.subgroupMap_surjective _)
  let : Fintype A := Fintype.ofFinite _
  have hd : Module.finrank (IntermediateField.fixedField A) T.base.functionField = Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card A T.base.functionField
  have hc : Nat.card A ≤ Nat.card (red).ker := Nat.card_le_card_of_surjective _ (ρ.subgroupMap_surjective _)
  let eqv := j.equivFieldRange.trans (IntermediateField.equivOfEq (tamePullback_fieldRange T hNM hN h3N))
  have hg := gonality_le_fixedField_degree_mul T.base_oneVariable ρ (red).ker
  change gonality K T.base.functionField ≤ Module.finrank (IntermediateField.fixedField A) T.base.functionField *
    gonality K (IntermediateField.fixedField A) at hg
  rw [hd, ← eqv.gonality_eq] at hg
  exact hg.trans (Nat.mul_le_mul_right _ hc)

/-- The tame gonality divided by the principal index cannot increase under
refinement; this form avoids integer division and preserves strict bounds. -/
theorem gonality_refinement_ratio :
    gonality K T.base.functionField * principalIndex N ≤
      gonality K (U).base.functionField * principalIndex M := by
  calc
    _ ≤ (Nat.card (red).ker * gonality K (U).base.functionField) * principalIndex N :=
      Nat.mul_le_mul_right _ (gonality_le_kernel_mul T hNM hN h3N)
    _ = _ := by rw [← card_reductionKernel_mul_index (p := p) hNM h3N T.fine]; ring

/-- A weak or strict tame upper bound persists at every fine multiple. -/
theorem tame_upper_of_refinement {c : ℕ}
    (hb : c * gonality K (U).base.functionField ≤ principalIndex N) :
    c * gonality K T.base.functionField ≤ principalIndex M := by
  calc
    _ ≤ c * (Nat.card (red).ker * gonality K (U).base.functionField) :=
      Nat.mul_le_mul_left c (gonality_le_kernel_mul T hNM hN h3N)
    _ = Nat.card (red).ker * (c * gonality K (U).base.functionField) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hb).trans_eq
      (card_reductionKernel_mul_index (p := p) hNM h3N T.fine)

theorem tame_strict_upper_of_refinement {c : ℕ}
    (hb : c * gonality K (U).base.functionField < principalIndex N) :
    c * gonality K T.base.functionField < principalIndex M := by
  calc
    _ ≤ c * (Nat.card (red).ker * gonality K (U).base.functionField) :=
      Nat.mul_le_mul_left c (gonality_le_kernel_mul T hNM hN h3N)
    _ = Nat.card (red).ker * (c * gonality K (U).base.functionField) := by ring
    _ < _ := (Nat.mul_lt_mul_of_pos_left hb Nat.card_pos).trans_eq
      (card_reductionKernel_mul_index (p := p) hNM h3N T.fine)

omit [IsAlgClosed K] [Fact p.Prime] in
include T in
/-- Tameness of a full marking passes to its divisors. -/
theorem tame_of_dvd {d : ℕ} (h : d ∣ M) : (d : K) ≠ 0 :=
  (not_congr (CharP.cast_eq_zero_iff K p d)).mpr
    (fun hp => T.tame ((CharP.cast_eq_zero_iff K p M).mpr (hp.trans h)))

/-- The level-four Legendre component gives the tame upper bound at every
tame multiple of four. -/
theorem tame_upper_of_four_dvd (h : 4 ∣ M) :
    24 * gonality K T.base.functionField ≤ principalIndex M := by
  let V := reduceMark T h (tame_of_dvd T h) (by decide)
  let : NeZero (2 : K) := ⟨tame_of_dvd T ((by decide : 2 ∣ 4).trans h)⟩
  obtain ⟨S, g, hS, hg⟩ := IgusaLevelFour.exists_conicMark_orbit K V
  have hb := IgusaLevelFour.base_gonality_of_translate K V g hS (hg ▸ mem_connectedComponent)
  apply tame_upper_of_refinement T h (tame_of_dvd T h) (by decide)
  change 24 * gonality K V.base.functionField ≤ principalIndex 4
  rw [hb, principalIndex_four, mul_one]

#print axioms gonality_refinement_ratio
#print axioms tame_upper_of_four_dvd
end
end IgusaAuxiliaryDescent
