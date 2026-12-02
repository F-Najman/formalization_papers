import IgusaTowerGonality

/-! The finite groups for forgetting an auxiliary prime-to-characteristic level. -/

namespace IgusaGonality

open scoped MatrixGroups

variable {p e N M P : ℕ}

@[simp] theorem tameReduction_fst (hNM : N ∣ M) (g : LevelGroup p e M) :
    (tameReduction p e hNM g).1 = g.1 := rfl

theorem tameReduction_snd_apply (hNM : N ∣ M) (g : LevelGroup p e M) (i j : Fin 2) :
    (tameReduction p e hNM g).2 i j = ZMod.castHom hNM (ZMod N) (g.2 i j) := rfl

/-- Pulling a subgroup back along tame level reduction preserves its index. -/
theorem tameReduction_index_comap (hNM : N ∣ M) (H : Subgroup (LevelGroup p e N)) :
    (H.comap (tameReduction p e hNM)).index = H.index :=
  H.index_comap_of_surjective (tameReduction_surjective p e hNM)

@[simp] theorem diagonalSign_mem_comap_tameReduction (hNM : N ∣ M)
    (H : Subgroup (LevelGroup p e N)) :
    diagonalSign p e M ∈ H.comap (tameReduction p e hNM) ↔ diagonalSign p e N ∈ H := by
  change tameReduction p e hNM (diagonalSign p e M) ∈ H ↔ diagonalSign p e N ∈ H
  rw [tameReduction_diagonalSign]

@[simp] theorem tameReduction_refl (p e N : ℕ) :
    tameReduction p e (dvd_refl N) = MonoidHom.id (LevelGroup p e N) := by
  have h : ZMod.castHom (dvd_refl N) (ZMod N) = RingHom.id (ZMod N) :=
    Subsingleton.elim _ _
  rw [tameReduction, h, Matrix.SpecialLinearGroup.map_id]
  rfl

/-- Reduction in a tower is the reduction along the composite divisibility. -/
theorem tameReduction_comp (p e : ℕ) {N M P : ℕ} (hNM : N ∣ M) (hMP : M ∣ P) :
    (tameReduction p e hNM).comp (tameReduction p e hMP) =
      tameReduction p e (hNM.trans hMP) := by
  have h : (ZMod.castHom hNM (ZMod N)).comp (ZMod.castHom hMP (ZMod M)) =
      ZMod.castHom (hNM.trans hMP) (ZMod N) := Subsingleton.elim _ _
  apply MonoidHom.ext
  intro g
  refine Prod.ext rfl ?_
  change ((Matrix.SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N))).comp
      (Matrix.SpecialLinearGroup.map (ZMod.castHom hMP (ZMod M)))) g.2 =
    Matrix.SpecialLinearGroup.map (ZMod.castHom (hNM.trans hMP) (ZMod N)) g.2
  rw [Matrix.SpecialLinearGroup.map_comp_map, h]

/-- Pulling a subgroup back through two reductions agrees with the direct pullback. -/
theorem comap_tameReduction_comp (hNM : N ∣ M) (hMP : M ∣ P)
    (H : Subgroup (LevelGroup p e N)) :
    (H.comap (tameReduction p e hNM)).comap (tameReduction p e hMP) =
      H.comap (tameReduction p e (hNM.trans hMP)) := by
  rw [Subgroup.comap_comap, tameReduction_comp]

/-- The auxiliary factor `p * N + 1` is coprime to both the characteristic and the old
level. Its product with the old level is a tame multiple of level at least three. -/
theorem auxiliary_tame_multiple (hp : p.Prime) (hN : 0 < N) (hpN : ¬ p ∣ N) :
    N.Coprime (p * N + 1) ∧ p.Coprime (p * N + 1) ∧
      3 ≤ N * (p * N + 1) ∧ N ∣ N * (p * N + 1) ∧ ¬ p ∣ N * (p * N + 1) := by
  have hNQ : N.Coprime (p * N + 1) :=
    (Nat.coprime_mul_right_add_right N 1 p).2 (Nat.coprime_one_right N)
  have hpQ : p.Coprime (p * N + 1) :=
    (Nat.coprime_mul_left_add_right p 1 N).2 (Nat.coprime_one_right p)
  refine ⟨hNQ, hpQ, ?_, dvd_mul_right _ _, ?_⟩
  · have hp_le : p ≤ p * N := by simpa using Nat.mul_le_mul_left p hN
    calc
      3 ≤ p * N + 1 := by have := hp.two_le; omega
      _ ≤ N * (p * N + 1) := by simpa using Nat.mul_le_mul_right (p * N + 1) hN
  · exact fun h ↦ (hp.dvd_mul.mp h).elim hpN (hp.coprime_iff_not_dvd.mp hpQ)

#print axioms tameReduction_surjective
#print axioms tameReduction_diagonalSign
#print axioms tameReduction_index_comap
#print axioms diagonalSign_mem_comap_tameReduction
#print axioms tameReduction_refl
#print axioms tameReduction_comp
#print axioms comap_tameReduction_comp
#print axioms auxiliary_tame_multiple

end IgusaGonality
