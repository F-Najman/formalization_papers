import TauCeti.LinearAlgebra.Matrix.Rank
import DensityMordellLangScaledFibrePivot

/-! # Selecting a nonzero relation pivot on a specified fibre -/

namespace GonalityDensity

open Matrix

/-- At every specified fibre, select a nonsingular pivot whose columns span the
entire relation space of that fibre. The original matrix may have any number
of redundant columns. -/
theorem exists_complete_fibre_relation_pivot {k B J : Type*} [Field k]
    [Fintype B] [Fintype J] (Z : Matrix B J k) :
    ∃ (r : Fin Z.rank ↪ B) (c : Fin Z.rank ↪ J),
      (Z.submatrix r c).det ≠ 0 ∧
        (Z.submatrix id c).mulVecLin.range = Z.mulVecLin.range := by
  classical
  obtain ⟨r, c, hd⟩ := (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := Z)).mp le_rfl
  refine ⟨r, c, hd, ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro u ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    apply (Matrix.le_rank_iff_exists_det_submatrix_ne_zero
      (A := Z.submatrix id c)).mpr
    exact ⟨r, Function.Embedding.refl _, hd⟩

#print axioms exists_complete_fibre_relation_pivot

end GonalityDensity
