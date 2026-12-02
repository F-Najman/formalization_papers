import IgusaGeometricQuotients

/-! # The tame (Igusa exponent zero) case of the subgroup inequalities -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaFullLevelUniversal IgusaPrincipalMass IgusaGonality IgusaMarkedTower
open scoped MatrixGroups IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

private abbrev t (hs : T.Stable) (g : LevelGroup p 0 N) := componentIso T.tame T.fine T.point hs g.2

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem tame_over (hs : T.Stable) (g : LevelGroup p 0 N) : (T.t hs g).hom ≫ T.baseMap = T.baseMap := by
  let m : fullLevelScheme K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N T.tame T.fine).hom
  let a := (schemeIso T.tame T.fine (Matrix.SpecialLinearGroup.toGL g.2)).hom
  have H : (T.t hs g).hom ≫ T.inclusion = T.inclusion ≫ a := componentMap_over T.tame T.fine T.point hs g.2
  have H' : a ≫ m = m := schemeIso_over T.tame T.fine _
  change (T.t hs g).hom ≫ T.inclusion ≫ m = T.inclusion ≫ m
  rw [← Category.assoc, H, Category.assoc, H']

/-- The actual level group on the tame component, with the exponent-zero unit factor. -/
def tameFieldAction (hs : T.Stable) : LevelGroup p 0 N →* (T.base.functionField ≃ₐ[K] T.base.functionField) where
  toFun g := {
    __ := (T.t hs g).hom.functionFieldEquiv
    commutes' := fun a => by
      let _ : (T.t hs g).hom.IsOver (Spec (.of K)) := ⟨T.tame_over hs g⟩
      exact (T.t hs g).hom.functionFieldMap_algebraMap K a }
  map_one' := by
    ext x
    change (T.t hs 1).hom.functionFieldMap x = x
    have H : (T.t hs 1).hom = 𝟙 _ := componentMap_one T.tame T.fine T.point hs
    simp only [H, Scheme.Hom.functionFieldMap_id, CommRingCat.id_apply]
  map_mul' g h := by
    ext x
    change (T.t hs (g*h)).hom.functionFieldMap x = (T.t hs g).hom.functionFieldMap ((T.t hs h).hom.functionFieldMap x)
    have H : (T.t hs (g*h)).hom = (T.t hs g).hom ≫ (T.t hs h).hom := componentMap_mul T.tame T.fine T.point hs g.2 h.2
    simp only [H, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
theorem tameFieldAction_sign (hs : T.Stable) : T.tameFieldAction hs (diagonalSign p 0 N) = 1 := by
  have H : (T.t hs (diagonalSign p 0 N)).hom = 𝟙 _ := by
    apply (cancel_mono T.inclusion).mp
    exact (componentMap_over T.tame T.fine T.point hs (-1)).trans
      ((congrArg (T.inclusion ≫ ·) (schemeIso_negOne T.tame T.fine)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  ext x
  change (T.t hs (diagonalSign p 0 N)).hom.functionFieldMap x = x
  simp only [H, Scheme.Hom.functionFieldMap_id, CommRingCat.id_apply]

def tameFixed (hs : T.Stable) (H : Subgroup (LevelGroup p 0 N)) :=
  IntermediateField.fixedField (H.map (T.tameFieldAction hs))

omit [IsAlgClosed K] [CharP K p] in
/-- The subgroup reduction of Theorem 7.5 at exponent zero for arbitrary tame level. -/
theorem tame_quotient_lower (hs : T.Stable) (H : Subgroup (LevelGroup p 0 N)) (hH : diagonalSign p 0 N ∈ H)
    {c b : ℕ} (hbase : c*principalIndex N ≤ b*gonality K T.base.functionField) :
    c*H.index ≤ b*gonality K (T.tameFixed hs H) := by
  let _ : NeZero (p^0) := ⟨by simp⟩
  apply transfer_lower_bound T.base_oneVariable (T.tameFieldAction hs) H hbase
  apply quotient_degree_index_le _ H hH (T.tameFieldAction_sign hs) (diagonalSign_ne_one T.fine)
  simpa only [pow_zero, Nat.totient_one, one_mul] using (card_igusa_level_group (e := 0) (Fact.out : p.Prime) T.fine)

/-- Theorem 7.5 at tame level three and Igusa exponent zero on either component. -/
theorem levelThree_theorem_7_5_zero {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (M : Mark k p 3) (H : Subgroup (LevelGroup p 0 3)) (hH : diagonalSign p 0 3 ∈ H) :
    (p-1)*H.index ≤ 12*(p^2+1)*gonality k (M.tameFixed M.levelThreeStable H) := by
  apply M.tame_quotient_lower M.levelThreeStable H hH
  rw [IgusaLevelThreeGonality.gonality_base, IgusaLevelThreeBinary.principalIndex_three, mul_one, mul_comm (p-1)]
  exact Nat.mul_le_mul_left 12 (by nlinarith [Nat.sub_le p 1, Nat.le_mul_self p])

omit [IsAlgClosed K] [CharP K p] in
/-- The tame part of Proposition 7.6(b) follows by pullback for every stable component. -/
theorem tame_proposition_7_6_b (hs : T.Stable) (H : Subgroup (LevelGroup p 0 N)) (hH : diagonalSign p 0 N ∈ H) :
    gonality K T.base.functionField * H.index ≤ principalIndex N * gonality K (T.tameFixed hs H) := by
  apply T.tame_quotient_lower hs H hH
  exact (mul_comm _ _).le


end
end IgusaMarkedTower.Mark
