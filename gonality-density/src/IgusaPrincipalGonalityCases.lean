import IgusaNormalizedInfimum
import IgusaNormalizedQuotientRefinement
import IgusaFiveGonality

/-! # Proposition 7.6 at multiples of four and five and Remark 7.7(b) -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower IgusaAuxiliaryDescent
open scoped IntermediateField
namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [Fact p.Prime] [CharP K p]

theorem tame_strict_of_five_dvd [NeZero N] (T : Mark K p N) (h : 5 ∣ N) :
    24 * gonality K T.base.functionField < principalIndex N := by
  apply tame_strict_upper_of_refinement T h (tame_of_dvd T h) (by decide)
  rw [IgusaLevelFive.base_gonality, principalIndex_five]; decide

/-- The full positive Igusa gonality at every tame multiple of four or five. -/
theorem proposition_7_6_a_of_four_or_five_dvd [NeZero N] (T : Mark K p N)
    (h : 4 ∣ N ∨ 5 ∣ N) (n : ℕ) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField :=
  marked_gonality_eq_of_tame_bound T
    (h.elim (tame_upper_of_four_dvd T) (fun h => (tame_strict_of_five_dvd T h).le)) n

/-- At every tame multiple of five, each positive-level minimizer descends
along the actual projection to the tame component. -/
theorem minimizer_descends_of_five_dvd [NeZero N] (T : Mark K p N) (h : 5 ∣ N) (n : ℕ)
    {z : (T.positive n).functionField}
    (hz : Module.finrank K⟮z⟯ (T.positive n).functionField = gonality K (T.positive n).functionField) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom :=
  marked_minimizer_descends_of_tame_strict T (tame_strict_of_five_dvd T h) n hz

variable (K p) (hN : 0 < N) (ht : ¬ p ∣ N)

theorem proposition_7_6_b_of_five_dvd (h : 5 ∣ N) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) :
    presentationBaseGonality K p hN ht * H.index ≤
      principalIndex N * gonality K (modularQuotient K p N hN ht e H).toScheme.functionField := by
  have hn := Nat.le_of_dvd hN h
  have hm : presentationLevel p N = N := by simp [presentationLevel, show 3 ≤ N by omega]
  let : NeZero (presentationLevel p N) := ⟨by rw [hm]; exact hN.ne'⟩
  have h' : 5 ∣ presentationLevel p N := by rwa [hm]
  apply proposition_7_6_b K p hN ht (by omega) e H hH
  rw [← congrArg principalIndex hm]
  exact (tame_strict_of_five_dvd (N := presentationLevel p N) (presentationMark K p N hN ht) h').le

end
end IgusaAllTame

namespace IgusaNormalizedGonality
/-- The real infimum in Remark 7.7(b) for every prime characteristic. -/
theorem remark_7_7_b {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    sInf (ratios K p Set.univ) = sInf (ratios K p {0}) := by
  by_cases hp : p = 2
  · subst p
    have h5 : ((5 : ℕ) : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K 2 5)).mpr (by decide)
    exact infimum_eq_tame_of_level h5 (by decide) (fun V =>
      (IgusaAllTame.tame_strict_of_five_dvd V (dvd_refl 5)).le)
  · exact remark_7_7_b_odd hp

#print axioms remark_7_7_b
#print axioms IgusaAllTame.proposition_7_6_a_of_four_or_five_dvd
#print axioms IgusaAllTame.minimizer_descends_of_five_dvd
#print axioms IgusaAllTame.proposition_7_6_b_of_five_dvd
end IgusaNormalizedGonality
