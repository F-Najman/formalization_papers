import IgusaTameCuspUnipotent

/-! # The bottom-row labels of marked Tate cusp translates -/
open TauCeti IgusaMarkedTower IgusaGonality IgusaTameCusp
open scoped MatrixGroups

namespace IgusaPrimeCuspLabels
noncomputable section

/-- The two entries used to label a cusp by the bottom row of its level matrix. -/
def bottomRow {p N : ℕ} (g : LevelGroup p 0 N) : ZMod N × ZMod N :=
  (g.2 1 0, g.2 1 1)

private theorem eq_unipotent_mul_of_bottomRow_eq {p N : ℕ}
    (g h : LevelGroup p 0 N) (he : bottomRow g = bottomRow h) :
    ∃ r : ZMod N, h = unipotentElement r * g := by
  let k := h * g⁻¹
  have hw (j : Fin 2) : h.2 1 j = g.2 1 j := by
    fin_cases j
    · exact (congrArg Prod.fst he).symm
    · exact (congrArg Prod.snd he).symm
  have hk (j : Fin 2) : k.2 1 j = (1 : SL(2, ZMod N)) 1 j := by
    calc
      _ = (g * g⁻¹).2 1 j := by
        change (((h.2 * (g⁻¹).2 : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j) =
          (((g.2 * (g⁻¹).2 : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j)
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, hw]
      _ = _ := by rw [mul_inv_cancel]; rfl
  have hk0 : k.2 1 0 = 0 := by simpa [Matrix.one_apply] using hk 0
  have hk1 : k.2 1 1 = 1 := by simpa [Matrix.one_apply] using hk 1
  have hk00 : k.2 0 0 = 1 := by
    have H := k.2.property
    rw [Matrix.det_fin_two, hk0, hk1, mul_one, mul_zero, sub_zero] at H
    exact H
  let r := k.2 0 1
  have H : k = unipotentElement r := by
    apply Prod.ext
    · have : Subsingleton (ZMod (p^0))ˣ := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [unipotentElement, Matrix.SpecialLinearGroup.transvection, Matrix.transvection,
          hk0, hk1, hk00, r]
  refine ⟨r, ?_⟩
  have HH := congrArg (· * g) H
  simpa only [k, mul_assoc, inv_mul_cancel, mul_one] using HH

private theorem unipotent_pow {p N : ℕ} (n : ℕ) :
    (unipotentElement (p := p) (1 : ZMod N)) ^ n = unipotentElement (n : ZMod N) := by
  induction n with
  | zero =>
    simp [unipotentElement, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply Prod.ext
    · change (1 : (ZMod (p^0))ˣ) * 1 = 1
      exact one_mul _
    · change Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide)
          (n : ZMod N) *
        Matrix.SpecialLinearGroup.transvection (by decide) (1 : ZMod N) =
        Matrix.SpecialLinearGroup.transvection (by decide) (↑(n + 1) : ZMod N)
      rw [← Matrix.SpecialLinearGroup.transvection_add, Nat.cast_succ]

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (T : Mark K p N)

local notation "ρ" => Mark.tameFieldAction T (Theorem12.tameComponent_stable T)

/-- A cusp obtained from the Tate place, using the inverse pullback convention. -/
def cuspTranslate (P : Place K T.base.functionField) (g : LevelGroup p 0 N) :
    Place K T.base.functionField :=
  P.map ((ρ) g).symm

theorem cuspTranslate_eq_of_bottomRow_eq (P : Place K T.base.functionField)
    (hfix : P.map ((ρ) (unipotentElement (1 : ZMod N))) = P)
    (g h : LevelGroup p 0 N) (he : bottomRow g = bottomRow h) :
    cuspTranslate T P g = cuspTranslate T P h := by
  obtain ⟨r, rfl⟩ := eq_unipotent_mul_of_bottomRow_eq g h he
  let u := unipotentElement (p := p) (1 : ZMod N)
  have hu : ∀ n : ℕ, P.map ((ρ) (u ^ n)) = P := by
    intro n
    induction n with
    | zero =>
      have h : u ^ 0 = 1 := pow_zero u
      rw [h, map_one]
      exact Place.map_refl P
    | succ n ih =>
      rw [pow_succ, map_mul]
      change P.map (((ρ) (u ^ n)) * ((ρ) u)) = P
      change P.map (((ρ) u).trans ((ρ) (u ^ n))) = P
      rw [← Place.map_map, hfix, ih]
  have hr : P.map ((ρ) (unipotentElement r)) = P := by
    simpa only [u, unipotent_pow, ZMod.natCast_zmod_val] using hu r.val
  have hi : P.map ((ρ) (unipotentElement r)).symm = P := by
    have H := Place.map_symm_map ((ρ) (unipotentElement r)) P
    rwa [hr] at H
  unfold cuspTranslate
  rw [map_mul]
  change P.map ((ρ) g).symm =
    P.map (((ρ) (unipotentElement r)).symm.trans ((ρ) g).symm)
  rw [← Place.map_map, hi]

@[simp] theorem cuspTranslate_sign (P : Place K T.base.functionField) (g : LevelGroup p 0 N) :
    cuspTranslate T P (diagonalSign p 0 N * g) = cuspTranslate T P g := by
  unfold cuspTranslate
  rw [map_mul, T.tameFieldAction_sign, one_mul]

omit [NeZero N] [Fact p.Prime] in
theorem bottomRow_sign (g : LevelGroup p 0 N) :
    bottomRow (diagonalSign p 0 N * g) = (-(bottomRow g).1, -(bottomRow g).2) := by
  have h : (diagonalSign p 0 N * g).2 = -g.2 := by
    change (-1 : SL(2, ZMod N)) * g.2 = -g.2
    rw [neg_mul, one_mul]
  unfold bottomRow
  rw [h]
  rfl

/-- If the cusp row has nonzero first entry, choose the sign giving the integer
representative between one and N/2. -/
theorem exists_normalized_cuspTranslate (P : Place K T.base.functionField) (g : LevelGroup p 0 N)
    (hc : (bottomRow g).1 ≠ 0) :
    ∃ h : LevelGroup p 0 N, cuspTranslate T P h = cuspTranslate T P g ∧
      0 < (bottomRow h).1.val ∧ (bottomRow h).1.val ≤ N / 2 := by
  by_cases hg : (bottomRow g).1.val ≤ N / 2
  · exact ⟨g, rfl, ZMod.val_pos.mpr hc, hg⟩
  · refine ⟨diagonalSign p 0 N * g, cuspTranslate_sign T P g, ?_⟩
    rw [bottomRow_sign]
    change 0 < (-(bottomRow g).1).val ∧ (-(bottomRow g).1).val ≤ N / 2
    let : NeZero (bottomRow g).1 := ⟨hc⟩
    have hlt : (bottomRow g).1.val < N := ZMod.val_lt _
    rw [ZMod.val_neg_of_ne_zero]
    omega

#print axioms cuspTranslate_eq_of_bottomRow_eq
#print axioms exists_normalized_cuspTranslate

end
end IgusaPrimeCuspLabels
