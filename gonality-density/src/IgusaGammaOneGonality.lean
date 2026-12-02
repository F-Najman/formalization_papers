import IgusaGammaOneRational
import IgusaGammaOneDegree
import IgusaNormalizedQuotientGonality
import IgusaTameRefinementGonality

/-! # Tame gonality bounds from the single-mark curves at levels seven through nine -/

open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli IgusaAuxiliaryDescent IgusaAuxiliaryCurve
open NajmanSupersingular.YOneModel
open scoped IntermediateField

namespace IgusaGammaOne

noncomputable section

private theorem index_seven : principalIndex 7 = 168 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := two_mul_principalIndex_eq_card_SL (N := 7) (by decide)
  rw [natCard_SL_fin_two_zmod] at h
  norm_num at h
  omega

private theorem index_eight : principalIndex 8 = 192 := by
  have h := two_mul_principalIndex_eq_card_SL (N := 8) (by decide)
  rw [show (8 : ℕ) = 2^3 by decide, Matrix.natCard_SL_zmod_pow (by decide),
    natCard_SL_fin_two_zmod, Fintype.card_fin] at h
  norm_num at h
  omega

private theorem index_nine : principalIndex 9 = 324 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := two_mul_principalIndex_eq_card_SL (N := 9) (by decide)
  rw [show (9 : ℕ) = 3^2 by decide, Matrix.natCard_SL_zmod_pow (by decide),
    natCard_SL_fin_two_zmod, Fintype.card_fin] at h
  norm_num at h
  omega

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem gonality_le_level_of_rational_yOne {N : ℕ} [NeZero N] (T : Mark K p N) (h4 : 4 ≤ N)
    (hr : letI := yOne_integral K p N h4 ((CharP.cast_eq_zero_iff K p N).not.mp T.tame)
          Nonempty ((geometricCurve N K).functionField ≃ₐ[K] RatFunc K)) :
    gonality K T.base.functionField ≤ N := by
  let := yOne_integral K p N h4 ((CharP.cast_eq_zero_iff K p N).not.mp T.tame)
  obtain ⟨e⟩ := hr
  let f := IgusaGammaOne.forgetFirst T h4
  let a := f.functionFieldAlgHom K
  let I := a.fieldRange
  have hg : gonality K I = 1 :=
    a.equivFieldRange.gonality_eq.symm.trans (e.gonality_eq.trans gonality_ratFunc)
  have hI : IsFunctionField K I := gonality_pos_iff.mp (by rw [hg]; decide)
  have hd : Module.finrank I T.base.functionField ≤ N := forgetFirst_field_degree_le T h4
  calc
    _ ≤ Module.finrank I T.base.functionField * gonality K I := gonality_le_finrank_mul_gonality hI
    _ ≤ N := by simpa only [hg, mul_one] using hd

/-- The actual full level-seven component has gonality at most seven. -/
theorem marked_gonality_le_seven (T : Mark K p 7) : gonality K T.base.functionField ≤ 7 :=
  gonality_le_level_of_rational_yOne T (by decide)
    ⟨yOneSeven_rational K p ((CharP.cast_eq_zero_iff K p 7).not.mp T.tame)⟩

/-- The actual full level-eight component has gonality at most eight. -/
theorem marked_gonality_le_eight (T : Mark K p 8) : gonality K T.base.functionField ≤ 8 :=
  gonality_le_level_of_rational_yOne T (by decide)
    ⟨yOneEight_rational K p ((CharP.cast_eq_zero_iff K p 8).not.mp T.tame)⟩

/-- The actual full level-nine component has gonality at most nine. -/
theorem marked_gonality_le_nine (T : Mark K p 9) : gonality K T.base.functionField ≤ 9 :=
  gonality_le_level_of_rational_yOne T (by decide)
    ⟨yOneNine_rational K p ((CharP.cast_eq_zero_iff K p 9).not.mp T.tame)⟩

variable {M : ℕ} [NeZero M] (T : Mark K p M)

/-- Every good tame multiple of seven satisfies the tame inequality in Proposition 7.6. -/
theorem tame_upper_of_seven_dvd (h : 7 ∣ M) : 24 * gonality K T.base.functionField ≤ principalIndex M := by
  apply tame_upper_of_refinement T h (tame_of_dvd T h) (by decide)
  rw [index_seven]
  have hb := marked_gonality_le_seven (reduceMark T h (tame_of_dvd T h) (by decide))
  omega

/-- The order-eight Tate family also gives the weak tame inequality at its multiples. -/
theorem tame_upper_of_eight_dvd (h : 8 ∣ M) : 24 * gonality K T.base.functionField ≤ principalIndex M := by
  apply tame_upper_of_refinement T h (tame_of_dvd T h) (by decide)
  rw [index_eight]
  have hb := marked_gonality_le_eight (reduceMark T h (tame_of_dvd T h) (by decide))
  omega

/-- Every good tame multiple of nine satisfies the strict tame inequality in Proposition 7.6. -/
theorem tame_strict_of_nine_dvd (h : 9 ∣ M) : 24 * gonality K T.base.functionField < principalIndex M := by
  apply tame_strict_upper_of_refinement T h (tame_of_dvd T h) (by decide)
  rw [index_nine]
  have hb := marked_gonality_le_nine (reduceMark T h (tame_of_dvd T h) (by decide))
  omega

/-- The full Igusa cover scales gonality exactly at every good tame multiple of seven. -/
theorem igusa_gonality_of_seven_dvd (h : 7 ∣ M) (n : ℕ) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField :=
  IgusaAllTame.marked_gonality_eq_of_tame_bound T (tame_upper_of_seven_dvd T h) n

/-- The normalized quotient bound at every good auxiliary level divisible by seven. -/
theorem normalized_quotient_of_seven_dvd (h : 7 ∣ M) {N : ℕ} (hNM : N ∣ M) (e : ℕ)
    (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H) :
    gonality K T.base.functionField * H.index ≤
      principalIndex M * gonality K (quotientCurve T hNM e H).toScheme.functionField :=
  (IgusaAllTame.presentation_quotient_bounds T hNM e H (tame_upper_of_seven_dvd T h)).2 hH

/-- The positive Igusa cover scales gonality exactly at every good tame multiple of nine. -/
theorem igusa_gonality_of_nine_dvd (h : 9 ∣ M) (n : ℕ) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField :=
  IgusaAllTame.marked_gonality_eq_of_tame_bound T (tame_strict_of_nine_dvd T h).le n

/-- At every good tame multiple of nine, every minimizer on a positive level descends. -/
theorem igusa_minimizer_descends_of_nine_dvd (h : 9 ∣ M) (n : ℕ) {z : (T.positive n).functionField}
    (hz : Module.finrank K⟮z⟯ (T.positive n).functionField = gonality K (T.positive n).functionField) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom :=
  IgusaAllTame.marked_minimizer_descends_of_tame_strict T (tame_strict_of_nine_dvd T h) n hz

/-- The normalized quotient bound at every good auxiliary level divisible by nine. -/
theorem normalized_quotient_of_nine_dvd (h : 9 ∣ M) {N : ℕ} (hNM : N ∣ M) (e : ℕ)
    (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H) :
    gonality K T.base.functionField * H.index ≤
      principalIndex M * gonality K (quotientCurve T hNM e H).toScheme.functionField :=
  (IgusaAllTame.presentation_quotient_bounds T hNM e H (tame_strict_of_nine_dvd T h).le).2 hH

#print axioms marked_gonality_le_seven
#print axioms tame_upper_of_eight_dvd
#print axioms tame_strict_of_nine_dvd
#print axioms igusa_gonality_of_seven_dvd
#print axioms normalized_quotient_of_seven_dvd
#print axioms igusa_gonality_of_nine_dvd
#print axioms igusa_minimizer_descends_of_nine_dvd
#print axioms normalized_quotient_of_nine_dvd

end
end IgusaGammaOne
