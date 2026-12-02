import IgusaAllTameTheorem75
import IgusaLevelFourMass

/-! # Proposition 7.6(b) for the modular quotient curves -/

open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower IgusaAuxiliaryCurve
open scoped MatrixGroups IntermediateField

namespace IgusaGonality

/-- An inequality for any subgroup of a finite group acting on a function field. -/
theorem gonality_index_le_card_mul_fixedField {k L G : Type*}
    [Field k] [Field L] [Algebra k L] [Group G] [Finite G]
    (hL : IsFunctionField k L) (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G) :
    gonality k L * H.index ≤
      Nat.card G * gonality k (IntermediateField.fixedField (H.map ρ)) := by
  let A := H.map ρ
  let : Finite A := Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  let : Fintype A := Fintype.ofFinite A
  have hd : Module.finrank (IntermediateField.fixedField A) L = Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card A L
  have hc : Nat.card A ≤ Nat.card H :=
    Nat.card_le_card_of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  calc
    _ ≤ (Nat.card A * gonality k (IntermediateField.fixedField A)) * H.index := by
      exact Nat.mul_le_mul_right _ (hd ▸ gonality_le_fixedField_degree_mul hL ρ H)
    _ = (Nat.card A * H.index) * gonality k (IntermediateField.fixedField A) := by ring
    _ ≤ (Nat.card H * H.index) * gonality k (IntermediateField.fixedField A) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by rw [H.card_mul_index]

end IgusaGonality

namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The tame gonality upper bound and the component's exact mass give equality
in the positive-level gonality estimate. -/
theorem marked_gonality_eq_of_tame_bound {M : ℕ} [NeZero M] (T : Mark K p M)
    (hbase : 24 * gonality K T.base.functionField ≤ principalIndex M) (n : ℕ) :
    gonality K (T.positive n).functionField =
      (p ^ (n + 1)).totient * gonality K T.base.functionField := by
  apply T.gonality_eq_of_mass _ n
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12)
  rw [exact_component_mass T]
  calc
    _ = (p - 1) * (24 * gonality K T.base.functionField) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbase

/-- If the tame gonality bound is strict, every function attaining the gonality
of a positive level descends to the tame component. -/
theorem marked_minimizer_descends_of_tame_strict {M : ℕ} [NeZero M] (T : Mark K p M)
    (hbase : 24 * gonality K T.base.functionField < principalIndex M)
    (n : ℕ) {z : (T.positive n).functionField}
    (hz : Module.finrank K⟮z⟯ (T.positive n).functionField = gonality K (T.positive n).functionField) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom := by
  apply T.minimizer_descends_of_mass _ n hz
  apply Nat.lt_of_mul_lt_mul_left (a := 12)
  rw [exact_component_mass T]
  calc
    _ = (p - 1) * (24 * gonality K T.base.functionField) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hbase (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

/-- A fine auxiliary presentation bounds the proper quotient via the index of the
specified subgroup at the retained level. The diagonal sign improves the constant. -/
theorem presentation_quotient_bounds {N M : ℕ} [NeZero M] (T : Mark K p M)
    (hNM : N ∣ M) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hbase : 24 * gonality K T.base.functionField ≤ principalIndex M) :
    let g := gonality K (quotientCurve T hNM e H).toScheme.functionField
    gonality K T.base.functionField * H.index ≤ 2 * principalIndex M * g ∧
      (diagonalSign p e N ∈ H →
        gonality K T.base.functionField * H.index ≤ principalIndex M * g) := by
  let hs := Theorem12.tameComponent_stable T
  dsimp only
  rw [(quotientCurveFunctionField T hNM e H).gonality_eq, ← tameReduction_index_comap hNM H]
  cases e with
  | zero =>
    let J := H.comap (tameReduction p 0 hNM)
    change _ ≤ _ * gonality K (T.tameFixed hs J) ∧
      (_ → _ ≤ _ * gonality K (T.tameFixed hs J))
    let : NeZero (p ^ 0) := ⟨by simp⟩
    constructor
    · have h := gonality_index_le_card_mul_fixedField T.base_oneVariable (T.tameFieldAction hs) J
      have hc : Nat.card (LevelGroup p 0 M) = 2 * principalIndex M := by
        simpa only [pow_zero, Nat.totient_one, one_mul] using
          (card_igusa_level_group (e := 0) (Fact.out : p.Prime) T.fine)
      rw [hc] at h
      exact h
    · intro hH
      exact T.tame_proposition_7_6_b hs J ((diagonalSign_mem_comap_tameReduction hNM H).mpr hH)
  | succ n =>
    let J := H.comap (tameReduction p (n + 1) hNM)
    change _ ≤ _ * gonality K (T.jointFixed hs n J) ∧
      (_ → _ ≤ _ * gonality K (T.jointFixed hs n J))
    let : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have he := marked_gonality_eq_of_tame_bound T hbase n
    constructor
    · have h := gonality_index_le_card_mul_fixedField (T.oneVariable n) (T.jointFieldAction hs n) J
      rw [he, card_igusa_level_group (Fact.out : p.Prime) T.fine] at h
      have ht : 0 < (p ^ (n + 1)).totient :=
        Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
      change _ ≤ 2 * ((p ^ (n + 1)).totient * principalIndex M) *
        gonality K (T.jointFixed hs n J) at h
      change gonality K T.base.functionField * J.index ≤ _
      apply Nat.le_of_mul_le_mul_left _ ht
      simpa only [mul_assoc, mul_left_comm ((p ^ (n + 1)).totient) 2] using h
    · intro hH
      exact T.joint_proposition_7_6_b n (T.jointFieldAction hs n) (T.jointFieldAction_sign hs n) J
        ((diagonalSign_mem_comap_tameReduction hNM H).mpr hH) he

variable (K) (p) {N : ℕ} (hN : 0 < N) (ht : ¬ p ∣ N)

private local instance presentationNeZero : NeZero (presentationLevel p N) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

/-- Tame gonality of the marked full-level component used in the fine presentation. -/
abbrev presentationBaseGonality : ℕ :=
  gonality K (presentationMark K p N hN ht).base.functionField

omit [Fact p.Prime] in
private theorem fine_presentation_level (h4 : 4 ≤ N) : presentationLevel p N = N := by
  simp [presentationLevel, show 3 ≤ N by omega]

private theorem modularQuotient_bounds (h4 : 4 ≤ N) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hbase : 24 * presentationBaseGonality K p hN ht ≤ principalIndex N) :
    let g := gonality K (modularQuotient K p N hN ht e H).toScheme.functionField
    presentationBaseGonality K p hN ht * H.index ≤ 2 * principalIndex N * g ∧
      (diagonalSign p e N ∈ H →
        presentationBaseGonality K p hN ht * H.index ≤ principalIndex N * g) := by
  have hM := fine_presentation_level p h4
  have hNM : N ∣ presentationLevel p N := by rw [hM]
  have hD := congrArg principalIndex hM
  have hbase' : 24 * presentationBaseGonality K p hN ht ≤ principalIndex (presentationLevel p N) :=
    hbase.trans_eq hD.symm
  have hb := presentation_quotient_bounds (presentationMark K p N hN ht) hNM e H hbase'
  rw [hD] at hb
  unfold modularQuotient presentationBaseGonality
  exact hb

/-- Proposition 7.6(b) on the proper geometric modular quotient. The only input on
its tame component is the upper bound on the gonality of the full-level curve. -/
theorem proposition_7_6_b (h4 : 4 ≤ N) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H)
    (hbase : 24 * presentationBaseGonality K p hN ht ≤ principalIndex N) :
    presentationBaseGonality K p hN ht * H.index ≤
      principalIndex N * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField :=
  (modularQuotient_bounds K p hN ht h4 e H hbase).2 hH

/-- The ordinary subgroup index gives a bound for every subgroup of the level group. -/
theorem modularQuotient_gonality_of_tame_bound (h4 : 4 ≤ N) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hbase : 24 * presentationBaseGonality K p hN ht ≤ principalIndex N) :
    presentationBaseGonality K p hN ht * H.index ≤
      2 * principalIndex N * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField :=
  (modularQuotient_bounds K p hN ht h4 e H hbase).1

private theorem levelFour_marked_base_gonality {M : ℕ} [NeZero M]
    (hM : M = 4) (T : Mark K p M) : gonality K T.base.functionField = 1 := by
  subst M
  have h4 : (4 : K) ≠ 0 := by exact_mod_cast T.tame
  let : NeZero (2 : K) := ⟨fun h => h4 (by rw [show (4 : K) = 2 * 2 by norm_num, h, zero_mul])⟩
  obtain ⟨S, g, hS, hg⟩ := IgusaLevelFour.exists_conicMark_orbit K T
  exact IgusaLevelFour.base_gonality_of_translate K T g hS (hg ▸ mem_connectedComponent)

private theorem presentationBaseGonality_of_level_eq_four
    (hM : presentationLevel p N = 4) :
    presentationBaseGonality K p hN ht = 1 :=
  levelFour_marked_base_gonality K p hM (presentationMark K p N hN ht)

/-- The tame component of the canonical level-four presentation is rational. -/
theorem presentationBaseGonality_four (ht : ¬ p ∣ 4) :
    presentationBaseGonality K p (by decide : 0 < 4) ht = 1 :=
  presentationBaseGonality_of_level_eq_four K p (by decide) ht
    (fine_presentation_level p (N := 4) le_rfl)

/-- Proposition 7.6(b) at tame level four in every odd prime characteristic. -/
theorem proposition_7_6_b_four (ht : ¬ p ∣ 4) (e : ℕ) (H : Subgroup (LevelGroup p e 4))
    (hH : diagonalSign p e 4 ∈ H) :
    H.index ≤ 24 * gonality K (modularQuotient K p 4 (by decide) ht e H).toScheme.functionField := by
  have hb := presentationBaseGonality_four K p ht
  have hbase : 24 * presentationBaseGonality K p (by decide : 0 < 4) ht ≤ principalIndex 4 := by
    rw [hb, principalIndex_four, mul_one]
  simpa only [hb, one_mul, principalIndex_four] using
    proposition_7_6_b K p (by decide) ht le_rfl e H hH hbase

#print axioms gonality_index_le_card_mul_fixedField
#print axioms marked_gonality_eq_of_tame_bound
#print axioms marked_minimizer_descends_of_tame_strict
#print axioms presentation_quotient_bounds
#print axioms proposition_7_6_b
#print axioms modularQuotient_gonality_of_tame_bound
#print axioms proposition_7_6_b_four

end
end IgusaAllTame
