import IgusaAuxiliaryCommonMark

/-! # Auxiliary fine level for the subgroup in Lemma 3.4 -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti IgusaAuxiliaryModuli IgusaAuxiliaryCommon IgusaTameAction IgusaTameComponents
open scoped MatrixGroups

namespace Paper63Standalone34

noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
  (G : Subgroup (GL (Fin 2) (ZMod N)))

omit [NeZero N] in
/-- The pullback of a full-determinant subgroup to any finer level has full determinant. -/
theorem liftSubgroup_fullDeterminant
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    (G.comap (reduceGL hNM)).map Matrix.GeneralLinearGroup.det = ⊤ := by
  apply eq_top_iff.mpr
  intro d _
  have hx : ZMod.unitsMap hNM d ∈ G.map Matrix.GeneralLinearGroup.det := by rw [hd]; trivial
  obtain ⟨x, hx, hxd⟩ := hx
  obtain ⟨y, hy⟩ := reduceGL_surjective hNM x
  let c := d * (Matrix.GeneralLinearGroup.det y)⁻¹
  have he : ZMod.unitsMap hNM (Matrix.GeneralLinearGroup.det y) = ZMod.unitsMap hNM d := by
    rw [← hxd, ← hy]
    exact (Matrix.GeneralLinearGroup.map_det (ZMod.castHom hNM (ZMod N)) y).symm
  have hc : ZMod.unitsMap hNM c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv, he, mul_inv_cancel]
  refine ⟨secondDiagonal M c * y, ?_, ?_⟩
  · change reduceGL hNM (secondDiagonal M c * y) ∈ G
    rw [map_mul, reduceGL_secondDiagonal, hc, map_one, one_mul, hy]
    exact hx
  · rw [map_mul, det_secondDiagonal]
    simp [c, mul_assoc]

omit [NeZero N] in
/-- Pulling back the level subgroup preserves the index appearing in the paper. -/
theorem liftSubgroup_index :
    (G.comap (reduceGL hNM)).index = G.index :=
  G.index_comap_of_surjective (reduceGL_surjective hNM)

omit [NeZero N] [NeZero M] in
/-- The scalar at a fine level is the scalar at the retained level after reduction. -/
theorem reduce_scalar {p : ℕ} (hM : p.Coprime M) (hN : p.Coprime N) :
    reduceGL hNM (Matrix.GeneralLinearGroup.scalar (Fin 2) (ZMod.unitOfCoprime p hM)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (ZMod.unitOfCoprime p hN) := by
  rw [reduceGL, Matrix.GeneralLinearGroup.map_scalar]
  congr 1
  apply Units.ext
  change ZMod.castHom hNM (ZMod N) (p : ZMod M) = (p : ZMod N)
  exact map_natCast _ _

/-- All positive levels admit a prime-to-p auxiliary presentation with the same index and
with the sign and determinant conditions of the paper. -/
theorem exists_fine_level {p : ℕ} [Fact p.Prime] (hg : ¬ p ∣ N)
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    ∃ (M : ℕ) (hM : 4 ≤ M) (hNM : N ∣ M) (hpM : ¬ p ∣ M),
      let H := G.comap (reduceGL hNM)
      ((-1 : GL (Fin 2) (ZMod M)) ∈ H) ∧
        H.map Matrix.GeneralLinearGroup.det = ⊤ ∧ H.index = G.index := by
  let M := N * (p ^ 2 + 1)
  have hp : p.Prime := Fact.out
  have hM' : 4 ≤ p ^ 2 + 1 := by nlinarith [hp.two_le]
  have hM : 4 ≤ M := hM'.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hpM : ¬ p ∣ M := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hg h
    · have hp2 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      have h1 := Nat.dvd_sub h hp2
      exact hp.not_dvd_one (by simpa only [Nat.add_sub_cancel_left] using h1)
  let hNM : N ∣ M := dvd_mul_right _ _
  let _ : NeZero M := ⟨by omega⟩
  refine ⟨M, hM, hNM, hpM, ?_, liftSubgroup_fullDeterminant hNM G hd,
    liftSubgroup_index hNM G⟩
  change reduceGL hNM (-1) ∈ G
  have he : reduceGL hNM (-1 : GL (Fin 2) (ZMod M)) = -1 := by
    apply Units.ext
    change (-(1 : Matrix (Fin 2) (Fin 2) (ZMod M))).map (ZMod.castHom hNM (ZMod N)) =
      -(1 : Matrix (Fin 2) (Fin 2) (ZMod N))
    rw [Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _)]
  rw [he]
  exact hs

#print axioms liftSubgroup_fullDeterminant
#print axioms liftSubgroup_index
#print axioms reduce_scalar
#print axioms exists_fine_level

end
end Paper63Standalone34
