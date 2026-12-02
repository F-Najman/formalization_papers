import X1191.PrimeFrickeArithmeticFields
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Fricke
import Mathlib.FieldTheory.Galois.Basic

/-! The Fricke generator for the marked arithmetic field at prime level. -/

open TauCeti Matrix MulOpposite
open scoped IntermediateField

namespace X1191.PrimeMarkedGenerator

open PrimeFrickeArithmeticFields
noncomputable section

variable (p : ℕ) [Fact p.Prime]

private abbrev H := H₁ p
private abbrev A := (H p).map (action p)
private abbrev E := FixedPoints.subfield (action p).range (FullField p)

def label (p : ℕ) : Fin 2 → ZMod p := ![0, 1]

private theorem mem_iff_fixes_row (g : G p) :
    g ∈ H p ↔ label p ᵥ* g.val = label p := by
  rw [GL2Mirabolic.mem_iff, funext_iff, Fin.forall_fin_two]
  simp [label, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The full-level Fricke function attached to the point `1/p`. -/
def fricke : FullField p := frickeModularFunction (label p)

private theorem action_apply (g : G p) (x : FullField p) :
    action p g x = unop (modularFunctionFieldGLAction p g⁻¹) x := by
  change (unop (modularFunctionFieldGLAction p g))⁻¹ x = _
  rw [map_inv, unop_inv]

private theorem fixes_of_mem (g : G p) (hg : g ∈ H p) : action p g (fricke p) = fricke p := by
  rw [action_apply, fricke, unop_modularFunctionFieldGLAction_frickeModularFunction,
    show label p ᵥ* (g⁻¹).val = label p from (mem_iff_fixes_row p _).mp ((H p).inv_mem hg)]

private theorem action_mem_of_fixes (g : G p) (hg : action p g (fricke p) = fricke p) : action p g ∈ A p := by
  have h₀ : label p ≠ 0 := by
    intro h
    have h₁ := congrFun h 1
    simp [label] at h₁
  have hrow : label p ᵥ* (g⁻¹).val ≠ 0 := by
    intro h
    apply h₀
    apply Matrix.vecMul_injective_of_isUnit (g⁻¹).isUnit
    simpa using h
  rw [action_apply, fricke, unop_modularFunctionFieldGLAction_frickeModularFunction,
    frickeModularFunction_eq_iff hrow h₀] at hg
  suffices ha : action p g⁻¹ ∈ A p by simpa using (A p).inv_mem ha
  rcases hg with h | h
  · exact Subgroup.mem_map_of_mem _ ((mem_iff_fixes_row p _).mpr h)
  · have hh : -g⁻¹ ∈ H p := (mem_iff_fixes_row p _).mpr <| by
      change label p ᵥ* (-(g⁻¹).val) = label p
      rw [Matrix.vecMul_neg, h, neg_neg]
    have ha := Subgroup.mem_map_of_mem (action p) hh
    rwa [show -g⁻¹ = (-1 : G p) * g⁻¹ by simp, map_mul,
      (action_eq_one p _).mpr (Or.inr rfl), one_mul] at ha

theorem fricke_mem : fricke p ∈ XOne p := by
  rintro ⟨_, g, hg, rfl⟩
  exact fixes_of_mem p g hg

private theorem fixed_eq_levelOne : E p = (modularFunctionFieldMapOfLevelOne p).fieldRange := by
  ext x
  rw [← forall_unop_modularFunctionFieldGLAction_apply_eq_iff]
  constructor
  · intro h g
    have hv : action p g⁻¹ x = x := h ⟨_, g⁻¹, rfl⟩
    simpa only [action_apply, inv_inv] using hv
  · rintro h ⟨_,g,rfl⟩
    exact (action_apply p g x).trans (h g⁻¹)

/-- Over the pullback of `ℚ(j)`, the single Fricke function for the marked row generates
the entire arithmetic field. -/
theorem generated : XOne p = Subfield.closure
    (((modularFunctionFieldMapOfLevelOne p).fieldRange : Set (FullField p)) ∪ {fricke p}) := by
  classical
  rw [← fixed_eq_levelOne p]
  have hr : Set.range (algebraMap (E p) (FullField p)) = (E p : Set (FullField p)) := Subtype.range_coe
  rw [← hr, ← IntermediateField.adjoin_toSubfield]
  have hfinite : Finite (action p).range := Finite.of_surjective _ (action p).rangeRestrict_surjective
  apply le_antisymm
  · intro x hx
    change x ∈ (E p)⟮fricke p⟯
    rw [← IsGalois.fixedField_fixingSubgroup (E p)⟮fricke p⟯, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨⟨_, g, rfl⟩, rfl⟩ := FixedPoints.toAlgAut_surjective (action p).range (FullField p) σ
    have hfix : action p g (fricke p) = fricke p := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (IntermediateField.mem_adjoin_simple_self (E p) (fricke p))
    exact hx ⟨_, action_mem_of_fixes p g hfix⟩
  · rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro x (⟨a, rfl⟩ | rfl)
    · rintro ⟨_,g,_,rfl⟩
      exact a.property ⟨_, g, rfl⟩
    · exact fricke_mem p

#print axioms generated

end
end X1191.PrimeMarkedGenerator
