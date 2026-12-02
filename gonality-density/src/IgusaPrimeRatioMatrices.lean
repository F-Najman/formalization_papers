import IgusaPrimeCuspLabels

/-! # Matrix coordinates for the prime-level Tate ratio -/
open TauCeti IgusaGonality IgusaPrimeCuspLabels
open scoped MatrixGroups

namespace IgusaPrimeRatioMatrices

/-- This determinant-one marking gives bottom row (1,0) and second top entry −1. -/
def poleMatrix (p N : ℕ) : LevelGroup p 0 N :=
  (1, ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; simp⟩)

@[simp] theorem poleMatrix_bottomRow (p N : ℕ) : bottomRow (poleMatrix p N) = (1, 0) := by
  rfl

@[simp] theorem poleMatrix_second_top (p N : ℕ) : (poleMatrix p N).2 0 1 = -1 := by
  rfl

theorem poleMatrix_second_top_ne_zero (p N : ℕ) [Nontrivial (ZMod N)] :
    (poleMatrix p N).2 0 1 ≠ 0 := by
  rw [poleMatrix_second_top]
  exact neg_ne_zero.mpr one_ne_zero

variable {p N : ℕ} [Nontrivial (ZMod N)] (g : LevelGroup p 0 N)

/-- If the lower left entry vanishes, both diagonal entries are nonzero. -/
theorem first_top_and_second_bottom_ne_zero (h : g.2 1 0 = 0) :
    g.2 0 0 ≠ 0 ∧ g.2 1 1 ≠ 0 := by
  have hd := g.2.property
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hd
  constructor
  · intro h'
    rw [h', zero_mul] at hd
    exact zero_ne_one hd
  · intro h'
    rw [h', mul_zero] at hd
    exact zero_ne_one hd

/-- If the lower right entry vanishes, the upper right entry is nonzero. -/
theorem second_top_ne_zero (h : g.2 1 1 = 0) : g.2 0 1 ≠ 0 := by
  intro h'
  have hd := g.2.property
  rw [Matrix.det_fin_two, h, h', mul_zero, zero_mul, sub_zero] at hd
  exact zero_ne_one hd

#print axioms poleMatrix_bottomRow
#print axioms poleMatrix_second_top_ne_zero
#print axioms first_top_and_second_bottom_ne_zero
#print axioms second_top_ne_zero

end IgusaPrimeRatioMatrices
