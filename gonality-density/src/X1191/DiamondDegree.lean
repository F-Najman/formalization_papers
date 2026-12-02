import X1191.UpperBound
import X1191.RowDiamond
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
import Mathlib.FieldTheory.Fixed
import Mathlib.Tactic

/-!
# The forgetful map on the fields of modular functions at level 191

Inside the full-level field of modular functions with cyclotomic Fourier coefficients,
take invariants under the upper triangular subgroup and the subgroup fixing the
row label `(0,1)` on the right. The inclusion of the former invariant field in the latter
has degree 95. This argument uses the kernel of the full-level action and Artin's
fixed-field theorem.
-/

namespace X1191.ModularFields

open TauCeti Matrix

noncomputable section

private abbrev G := GL (Fin 2) (ZMod 191)
abbrev FullField := modularFunctionField 191

instance : CharZero FullField :=
  charZero_of_injective_ringHom (modularFunctionFieldConst 191).injective

/-- The ring automorphism for the inverse of a change of level basis. -/
def action : G →* (FullField ≃+* FullField) :=
  (MulEquiv.inv' _).symm.toMonoidHom.comp (modularFunctionFieldGLAction 191)

theorem action_eq_one (g : G) : action g = 1 ↔ g = 1 ∨ g = -1 := by
  rw [action, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]
  exact modularFunctionFieldGLAction_eq_one_iff g

private abbrev H₁ := RowDiamond.group
private abbrev H₀ := GL2Borel (ZMod 191)

private theorem action_range_index : (H₁.map action).relIndex (H₀.map action) = 95 := by
  have hker : action.ker ≤ H₁.adjoinNegOne := by
    intro g hg
    rcases (action_eq_one g).mp hg with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.neg_one_mem_adjoinNegOne _
  have hsgn : H₁ ⊔ action.ker = H₁.adjoinNegOne := by
    apply le_antisymm (sup_le H₁.le_adjoinNegOne hker)
    intro g hg
    rcases hg with h | h
    · exact (show H₁ ≤ H₁ ⊔ action.ker from le_sup_left) h
    · have hneg : (-1 : G) ∈ H₁ ⊔ action.ker := (show action.ker ≤ H₁ ⊔ action.ker
          from le_sup_right) ((action_eq_one _).mpr (.inr rfl))
      simpa using (H₁ ⊔ action.ker).mul_mem hneg
        ((show H₁ ≤ H₁ ⊔ action.ker from le_sup_left) h)
  rw [Subgroup.relIndex_map_map, hsgn, sup_eq_left.mpr (hker.trans RowDiamond.signed_le),
    RowDiamond.signed_index]

private abbrev A₁ := H₁.map action
private abbrev A₀ := H₀.map action

/-- The subfield fixed by changes of basis preserving the marked point. -/
abbrev XOne := FixedPoints.subfield A₁ FullField

/-- The subfield fixed by changes of basis preserving the cyclic subgroup. -/
abbrev XZero := FixedPoints.subfield A₀ FullField

private theorem group_le : A₁ ≤ A₀ := Subgroup.map_mono RowDiamond.le_borel

theorem xZero_le_xOne : XZero ≤ XOne := by
  intro f hf g
  exact hf ⟨g.1, group_le g.2⟩

instance : Algebra XZero XOne := (Subfield.inclusion xZero_le_xOne).toAlgebra

/-- The level-191 forgetful inclusion computed directly on rational modular functions. -/
theorem forgetDegree : Module.finrank XZero XOne = 95 := by
  classical
  let : Finite A₁ := Finite.of_surjective _ (action.subgroupMap_surjective H₁)
  let : Finite A₀ := Finite.of_surjective _ (action.subgroupMap_surjective H₀)
  let : Fintype A₁ := Fintype.ofFinite A₁
  let : Fintype A₀ := Fintype.ofFinite A₀
  let : IsScalarTower XZero XOne FullField := .of_algebraMap_eq' rfl
  have h := Module.finrank_mul_finrank XZero XOne FullField
  rw [FixedPoints.finrank_eq_card A₁ FullField, FixedPoints.finrank_eq_card A₀ FullField,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  have hc := A₁.relIndex_mul_card A₀
  rw [inf_eq_left.mpr group_le, action_range_index] at hc
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.trans hc.symm)

open scoped IntermediateField

/-- On the arithmetic modular function field the remaining upper-bound input is
a degree-two inclusion of the displayed genus-two model into the Γ₀-field. -/
theorem exists_degree_380_of_fricke_model
    (embed : UpperBound.ModelField →+* XZero)
    (fricke : letI := embed.toAlgebra; Module.finrank UpperBound.ModelField XZero = 2) :
    ∃ f : XOne, Transcendental ℚ f ∧ Module.finrank ℚ⟮f⟯ XOne = 380 := by
  let := embed.toAlgebra
  let := (embed.comp (algebraMap (RatFunc ℚ) UpperBound.ModelField)).toAlgebra
  let := ((Subfield.inclusion xZero_le_xOne).comp (algebraMap (RatFunc ℚ) XZero)).toAlgebra
  let : IsScalarTower (RatFunc ℚ) UpperBound.ModelField XZero := .of_algebraMap_eq' rfl
  let : IsScalarTower (RatFunc ℚ) XZero XOne := .of_algebraMap_eq' rfl
  exact @UpperBound.exists_degree_380 XZero XOne _ _ _ _ _ _ _ _ _
    (@IsScalarTower.of_algebraMap_eq' ℚ (RatFunc ℚ) XOne _ _ _
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ _ (RingHom.ext_rat _ _))
    fricke (forgetDegree.trans UpperBound.diamondGroup_card.symm)

end

end X1191.ModularFields
