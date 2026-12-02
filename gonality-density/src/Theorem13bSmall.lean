import Theorem13b
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! # Unconditional cases of the density bound at small index -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped MatrixGroups
namespace Theorem13
noncomputable section

/-- An infinite family of closed points on a finite-type curve has positive degree. -/
theorem degree_pos_of_infinite {k : Type} [Field k] {C : Scheme} (f : C ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {d : ℕ} (h : (SporadicLifts.pointsOfDegree f d).Infinite) : 0 < d := by
  obtain ⟨x, hx, hd⟩ := h.nonempty
  have : IsClosedImmersion (C.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.mp hx
  let _ : C.Over (Spec (.of k)) := ⟨f⟩
  have hf : IsFinite (C.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have he := Scheme.fromSpecResidueField_comp_over (k := k) (X := C) x
  change C.fromSpecResidueField x ≫ f = Spec.algebraMap k (C.residueField x) at he
  rw [he] at hf
  have : Module.Finite k (C.residueField x) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hf)
  have hp : 0 < Module.finrank k (C.residueField x) := Module.finrank_pos
  rw [← hd, f.residueDegree_eq_finrank]
  exact hp

/-- Full determinant and the central sign bound the index by half the order of SL₂. -/
theorem two_mul_index_le_card_SL {N : ℕ} [NeZero N] (hl : 3 ≤ N)
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) : 2 * G.index ≤ Nat.card SL(2, ZMod N) := by
  let H := G.comap Matrix.SpecialLinearGroup.toGL
  let s : H := ⟨-1, by change Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N)) ∈ G; simpa using hs⟩
  have : Nontrivial H := ⟨⟨s,1,fun e ↦ IgusaTameAction.sl_negOne_ne_one hl (congrArg Subtype.val e)⟩⟩
  have h : 2 ≤ Nat.card H := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [← index_comap_toGL G hd, ← Subgroup.card_mul_index H]
  exact Nat.mul_le_mul_right _ h

/-- Through level six the bound holds on every locally finite-type curve over a field. -/
theorem density_bound_through_six {N p : ℕ} [NeZero N] (hl : N ≤ 6)
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) {k : Type} [Field k] {C : Scheme}
    (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] {d : ℕ}
    (h : (SporadicLifts.pointsOfDegree f d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  have hpos := degree_pos_of_infinite f h
  by_cases hN : N ≤ 3
  · exact small_level_bound hN G hpos
  apply density_bound_of_index_le_96 _ hpos
  have hG := two_mul_index_le_card_SL (by omega : 3 ≤ N) G hs hd
  suffices Nat.card SL(2, ZMod N) ≤ 192 by omega
  have h4 : 4 ≤ N := by omega
  interval_cases N
  · rw [show (4 : ℕ) = 2^2 by decide, Matrix.natCard_SL_zmod_pow (by decide : 2 ≠ 0), natCard_SL_fin_two_zmod]
    norm_num
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [natCard_SL_fin_two_zmod]
    norm_num
  · rw [show (6 : ℕ) = 2*3 by decide, Matrix.natCard_SL_zmod_mul (by decide : (2 : ℕ).Coprime 3),
      natCard_SL_fin_two_zmod, natCard_SL_fin_two_zmod]
    norm_num

#print axioms density_bound_through_six
end
end Theorem13
