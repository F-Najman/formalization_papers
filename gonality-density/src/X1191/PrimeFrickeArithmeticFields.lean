import X1191.PrimeFrickeArithmeticExpansion
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
import Mathlib.FieldTheory.Fixed

/-! The arithmetic forgetful inclusion at an odd prime level. -/

open Matrix TauCeti CongruenceSubgroup

namespace X1191.PrimeFrickeArithmeticFields
noncomputable section

variable (p : ℕ) [Fact (Nat.Prime p)]

abbrev FullField := modularFunctionField p
abbrev G := GL (Fin 2) (ZMod p)
abbrev H₁ := GL2Mirabolic (ZMod p)
abbrev H₀ := GL2Borel (ZMod p)

instance : CharZero (FullField p) :=
  charZero_of_injective_ringHom (modularFunctionFieldConst p).injective

/-- The inverse of the right action by a change of level basis. -/
def action : G p →* (FullField p ≃+* FullField p) :=
  (MulEquiv.inv' _).symm.toMonoidHom.comp (modularFunctionFieldGLAction p)

theorem action_eq_one (g : G p) : action p g = 1 ↔ g = 1 ∨ g = -1 := by
  rw [action, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]
  exact modularFunctionFieldGLAction_eq_one_iff g

private theorem mirabolic_le_borel : H₁ p ≤ H₀ p :=
  fun _ h ↦ GL2Borel.mem_iff.mpr (GL2Mirabolic.mem_iff.mp h).1

private theorem signed_le_borel : (H₁ p).adjoinNegOne ≤ H₀ p := by
  intro g hg
  rcases hg with h | h
  · exact mirabolic_le_borel p h
  · simpa using (H₀ p).mul_mem GL2Borel.neg_one_mem (mirabolic_le_borel p h)

private theorem signed_index (hp : 3 ≤ p) :
    2 * ((H₁ p).adjoinNegOne.relIndex (H₀ p)) = p - 1 := by
  have h := Subgroup.relIndex_mul_index (signed_le_borel p)
  have hb := projectiveIndex_GL2Borel_zmod_prime (Fact.out : Nat.Prime p)
  rw [Subgroup.projectiveIndex_eq_index GL2Borel.neg_one_mem] at hb
  have hg := two_mul_projectiveIndex_GL2Mirabolic_zmod p hp
  rw [Gamma1_prime_index p Fact.out, Subgroup.projectiveIndex_def] at hg
  change (H₀ p).index = p + 1 at hb
  rw [hb] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p+1 by omega)
  rw [mul_assoc, h]
  exact hg

private theorem action_range_index (hp : 3 ≤ p) :
    2 * (((H₁ p).map (action p)).relIndex ((H₀ p).map (action p))) = p - 1 := by
  have hker : (action p).ker ≤ (H₁ p).adjoinNegOne := by
    intro g hg
    rcases (action_eq_one p g).mp hg with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.neg_one_mem_adjoinNegOne _
  have hsgn : H₁ p ⊔ (action p).ker = (H₁ p).adjoinNegOne := by
    apply le_antisymm (sup_le (H₁ p).le_adjoinNegOne hker)
    intro g hg
    rcases hg with h | h
    · exact (show H₁ p ≤ H₁ p ⊔ (action p).ker from le_sup_left) h
    · have hneg : (-1 : G p) ∈ H₁ p ⊔ (action p).ker :=
        (show (action p).ker ≤ H₁ p ⊔ (action p).ker from le_sup_right)
          ((action_eq_one p _).mpr (.inr rfl))
      simpa using (H₁ p ⊔ (action p).ker).mul_mem hneg
        ((show H₁ p ≤ H₁ p ⊔ (action p).ker from le_sup_left) h)
  rw [Subgroup.relIndex_map_map, hsgn,
    sup_eq_left.mpr (hker.trans (signed_le_borel p)), signed_index p hp]

private abbrev A₁ := (H₁ p).map (action p)
private abbrev A₀ := (H₀ p).map (action p)

/-- The arithmetic fields attached to a marked point and a cyclic subgroup, respectively. -/
abbrev XOne := FixedPoints.subfield (A₁ p) (FullField p)
abbrev XZero := FixedPoints.subfield (A₀ p) (FullField p)

private theorem group_le : A₁ p ≤ A₀ p := Subgroup.map_mono (mirabolic_le_borel p)
theorem xZero_le_xOne : XZero p ≤ XOne p := fun _ hf g ↦ hf ⟨g.val, group_le p g.property⟩

instance : Algebra (XZero p) (XOne p) := (Subfield.inclusion (xZero_le_xOne p)).toAlgebra

theorem twice_forgetDegree (hp : 3 ≤ p) : 2 * Module.finrank (XZero p) (XOne p) = p - 1 := by
  classical
  let : Finite (A₁ p) := Finite.of_surjective _ ((action p).subgroupMap_surjective (H₁ p))
  let : Finite (A₀ p) := Finite.of_surjective _ ((action p).subgroupMap_surjective (H₀ p))
  let : Fintype (A₁ p) := Fintype.ofFinite (A₁ p)
  let : Fintype (A₀ p) := Fintype.ofFinite (A₀ p)
  let : IsScalarTower (XZero p) (XOne p) (FullField p) := .of_algebraMap_eq' rfl
  have h := Module.finrank_mul_finrank (XZero p) (XOne p) (FullField p)
  rw [FixedPoints.finrank_eq_card (A₁ p) (FullField p),
    FixedPoints.finrank_eq_card (A₀ p) (FullField p),
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  have hc := (A₁ p).relIndex_mul_card (A₀ p)
  rw [inf_eq_left.mpr (group_le p)] at hc
  rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.trans hc.symm), action_range_index p hp]

#print axioms twice_forgetDegree

end
end X1191.PrimeFrickeArithmeticFields
