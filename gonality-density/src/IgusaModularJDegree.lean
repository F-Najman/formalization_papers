import IgusaJointActionKernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
import IgusaTameRefinementGonality

/-! # The j-function on a marked modular component and its tame pullback -/
open AlgebraicGeometry CategoryTheory TauCeti
open TauCeti.AlgebraicGeometry
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryOrdinary IgusaAuxiliaryModuli
open IgusaAuxiliaryCurve IgusaAuxiliaryDescent IgusaTameAction
open scoped MatrixGroups IntermediateField
namespace IgusaModularDegree
noncomputable section

/-- Degree of a rational function under pullback along a field embedding. -/
theorem degree_pullback {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    (j : F →ₐ[K] L) (x : F) :
    Module.finrank K⟮j x⟯ L = Module.finrank K⟮x⟯ F * Module.finrank j.fieldRange L := by
  have he : (K⟮x⟯.map j).relfinrank j.fieldRange = Module.finrank K⟮x⟯ F := by
    rw [← IntermediateField.map_top, IntermediateField.relfinrank_map_map, IntermediateField.relfinrank_top_right]
  have h := IntermediateField.relfinrank_mul_finrank_top
    (show K⟮x⟯.map j ≤ j.fieldRange by rw [← IntermediateField.map_top]; exact IntermediateField.map_mono j le_top)
  rw [he, IntermediateField.adjoin_map, Set.image_singleton] at h
  exact h.symm

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero N] [NeZero M]
    [Fact p.Prime] [CharP K p] (T : Mark K p M)

/-- The germ of the actual elliptic family's j-invariant on the tame component. -/
def tameJ : T.base.functionField := T.base.germToFunctionField ⊤ (markedFamily T).curve.j

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The j-invariant is functorial on dominant morphisms of marked elliptic families. -/
theorem tameJ_naturality (U : Mark K p N) (f : markedFamily T ⟶ markedFamily U)
    [IsDominant (tameProjection T U f)] : (tameProjection T U f).functionFieldMap (tameJ U) = tameJ T := by
  have h := congrArg (fun t : Γ(U.base,⊤) ⟶ T.base.functionField => t (markedFamily U).curve.j)
    ((tameProjection T U f).germToFunctionField_functionFieldMap ⊤)
  exact h.trans (congrArg (T.base.germToFunctionField ⊤)
    (EllipticCurveGeom.appTop_j_of_isPullback f.isPullback f.zero_total))

theorem tameJ_fixed (g : LevelGroup p 0 M) :
    T.tameFieldAction (Theorem12.tameComponent_stable T) g (tameJ T) = tameJ T := by
  let f := componentFamilyMap T.tame T.fine T.point (Theorem12.tameComponent_stable T) g.2
  have : IsDominant (tameProjection T T f) := inferInstanceAs
    (IsDominant (componentIso T.tame T.fine T.point (Theorem12.tameComponent_stable T) g.2).hom)
  exact tameJ_naturality T T f

omit [IsAlgClosed K] [CharP K p] [Fact p.Prime] in
include T in
theorem signs_card (e : ℕ) : Nat.card (signs p e M) = 2 := by
  rw [signs, Nat.card_zpowers]
  apply orderOf_eq_prime _ (diagonalSign_ne_one T.fine)
  ext <;> simp [diagonalSign, sq]

/-- At every fine level the principal index divides the degree of the actual
j-function, as j is invariant under the faithful quotient by the signs. -/
theorem principalIndex_dvd_j_degree : principalIndex M ∣ Module.finrank K⟮tameJ T⟯ T.base.functionField := by
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let H : Subgroup (LevelGroup p 0 M) := ⊤
  have hc : Nat.card ρ.ker = 2 := by
    change Nat.card (T.tameFieldAction _).ker = 2
    rw [IgusaTameKernel.tame_kernel_all]
    exact signs_card T 0
  have he := fixedField_degree_mul_index ρ H le_top hc (card_igusa_level_group (p := p) (e := 0) Fact.out T.fine)
  simp only [H, Subgroup.index_top, mul_one, pow_zero, Nat.totient_one, one_mul] at he
  rw [← he]
  apply IntermediateField.finrank_dvd_of_le_left
  apply IntermediateField.adjoin_simple_le_iff.mpr
  rw [IntermediateField.mem_fixedField_iff]
  rintro _ ⟨g,_,rfl⟩
  exact tameJ_fixed T g

#print axioms tameJ_naturality
#print axioms principalIndex_dvd_j_degree
end
end IgusaModularDegree
