import IgusaTowerGonality


/-! # The level-five and index consequences in Remark 7.7 -/

open TauCeti IgusaGonality
namespace IgusaGonality

theorem principalIndex_five : principalIndex 5 = 60 := by
  rw [principalIndex_eq_level_mul_cuspCount, principalCuspCount_five]

/-- At tame level five, a genus-zero base and the ramification data imply
gonality φ(p^e) at every level. -/
theorem TowerData.gonality_five {k L : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    {p e : ℕ} (T : TowerData k L p e 5) (hg : genus k (T.levels 0) = 0) :
    gonality k L = (p^e).totient := by
  have hF := T.functionField 0 (Nat.zero_le e)
  obtain ⟨P⟩ := Place.nonempty hF
  have hD : Divisor.degree (Finsupp.single P (1 : ℤ)) = 1 := by
    simp [Divisor.degree_single, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  have hupper := gonality_le_genus_add_one hF isIntegrallyClosedIn_of_isAlgClosed hD
  have hpos := gonality_pos hF
  have hg1 : gonality k (T.levels 0) = 1 := by omega
  have hgen : 12 * genus k (T.levels 0) + 6 * principalCuspCount 5 = 12 + principalIndex 5 := by
    rw [hg, principalCuspCount_five, principalIndex_five]
  have h := (T.proposition_7_6_a (by decide) hgen (by rw [hg, hg1]; decide)).1
  simpa only [hg1, mul_one] using h

/-- Exact sharpness arithmetic in characteristics two and three for the full level-five tower. -/
theorem TowerData.sharp_five {k L : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    {p e : ℕ} (T : TowerData k L p e 5) (hp : p = 2 ∨ p = 3)
    (hg : genus k (T.levels 0) = 0) :
    (p-1)*((p^e).totient * principalIndex 5) = 12*(p^2+1)*gonality k L := by
  rw [T.gonality_five hg, principalIndex_five]
  rcases hp with rfl | rfl <;> simp <;> omega

/-- The index bound required in Poonen's argument for gonality at most d, using
the exact integer floor of the rational expression in Remark 7.7(c). -/
theorem poonen_index_bound {p D gon d : ℕ} (hp : p.Prime)
    (h : (p-1)*D ≤ 12*(p^2+1)*gon) (hd : gon ≤ d) :
    2*D ≤ (24*(p^2+1)*d)/(p-1) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr
  calc
    2*D*(p-1) = 2*((p-1)*D) := by ring
    _ ≤ 2*(12*(p^2+1)*d) := Nat.mul_le_mul_left 2 (h.trans (Nat.mul_le_mul_left _ hd))
    _ = _ := by ring

end IgusaGonality
