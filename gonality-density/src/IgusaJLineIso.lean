import IgusaAllTameProjectiveJ

/-! # The full modular quotient is the actual projective j-line -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaAuxiliaryModuli
open scoped MatrixGroups IntermediateField

namespace IgusaAllTame
noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] (p N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 0 < N) (ht : ¬ p ∣ N) (e : ℕ)

local notation "G" => LevelGroup p e N
local notation "C" => modularQuotient K p N hN ht e (⊤ : Subgroup G)
local notation "j₀" => jMap K p N hN ht e (⊤ : Subgroup G) (Subgroup.mem_top _)

private def jMapTopFieldEquiv : (projectiveLine K).functionField ≃ₐ[K] (C).toScheme.functionField := by
  let φ := (j₀).functionFieldAlgHom K
  have h : Module.finrank φ.fieldRange (C).toScheme.functionField = 1 := by
    change Module.finrank (j₀).functionFieldMap.hom.fieldRange (C).toScheme.functionField = 1
    rw [jMap_degree, Subgroup.index_top]
  exact AlgEquiv.ofBijective φ ⟨φ.injective,
    AlgHom.fieldRange_eq_top.mp (IntermediateField.finrank_eq_one_iff_eq_top.mp h)⟩

/-- The projective j-map identifies the quotient by the whole level group with the
projective line over the ground field. -/
def jLineIso : (C).toScheme ≅ projectiveLine K :=
  Scheme.isoOfFunctionFieldAlgEquiv (k := K)
    (Scheme.IsCurveOver.valuationRing_stalk K (C).toScheme)
    (Scheme.IsCurveOver.valuationRing_stalk K (projectiveLine K)) (jMapTopFieldEquiv K p N hN ht e)

@[simp] theorem jLineIso_hom : (jLineIso K p N hN ht e).hom = j₀ := by
  change Scheme.homOfFunctionFieldAlgHom (Scheme.IsCurveOver.valuationRing_stalk K (C).toScheme)
    ((j₀).functionFieldAlgHom K) = j₀
  exact Scheme.homOfFunctionFieldAlgHom_functionFieldAlgHom ..

instance isIso_jMap_top : IsIso j₀ := by
  rw [← jLineIso_hom K p N hN ht e]
  infer_instance

instance : (jLineIso K p N hN ht e).inv.IsOver (Spec (.of K)) := by
  unfold jLineIso
  infer_instance

variable (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H)

/-- The map from the proper subgroup quotient to the full group quotient. -/
def toTopQuotient (hH : diagonalSign p e N ∈ H) :
    (modularQuotient K p N hN ht e H).toScheme ⟶ (C).toScheme :=
  jMap K p N hN ht e H hH ≫ (jLineIso K p N hN ht e).inv

instance : IsDominant (toTopQuotient K p N hN ht e H hH) := by
  unfold toTopQuotient
  infer_instance

instance : IsFinite (toTopQuotient K p N hN ht e H hH) := by
  unfold toTopQuotient
  infer_instance

instance : (toTopQuotient K p N hN ht e H hH).IsOver (Spec (.of K)) := by
  unfold toTopQuotient
  infer_instance

/-- The j-map factors through the quotient by the whole level group. -/
@[reassoc, simp] theorem toTopQuotient_comp_jMap :
    toTopQuotient K p N hN ht e H hH ≫ j₀ = jMap K p N hN ht e H hH := by
  rw [toTopQuotient, ← jLineIso_hom K p N hN ht e, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Pullback from the full quotient gives the same descended j-invariant on the
subgroup quotient. -/
@[simp] theorem toTopQuotient_modularJ :
    (toTopQuotient K p N hN ht e H hH).functionFieldMap
      (modularJ K p N hN ht e (⊤ : Subgroup G)) =
      modularJ K p N hN ht e H := by
  rw [← jMap_coordinate K p N hN ht e (⊤ : Subgroup G) (Subgroup.mem_top _),
    ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp]
  simp only [toTopQuotient_comp_jMap, jMap_coordinate]

/-- The factor map to the full group quotient has the same degree as the j-map. -/
theorem toTopQuotient_degree :
    Module.finrank (toTopQuotient K p N hN ht e H hH).functionFieldMap.hom.fieldRange
      (modularQuotient K p N hN ht e H).toScheme.functionField = H.index := by
  let f := toTopQuotient K p N hN ht e H hH
  let g := jMap K p N hN ht e H hH
  have hw : f ≫ j₀ = g := toTopQuotient_comp_jMap K p N hN ht e H hH
  have hc : (f ≫ j₀).functionFieldMap = g.functionFieldMap := by simp only [hw]
  have hr : Set.range f.functionFieldMap.hom = Set.range g.functionFieldMap.hom := by
    have hs : Function.Surjective (j₀).functionFieldMap.hom :=
      (j₀).functionFieldEquiv.surjective
    change Set.range f.functionFieldMap = Set.range g.functionFieldMap
    rw [← hc, Scheme.Hom.functionFieldMap_comp]
    exact (Function.Surjective.range_comp hs f.functionFieldMap.hom).symm
  have h : f.functionFieldMap.hom.fieldRange = g.functionFieldMap.hom.fieldRange :=
    SetLike.coe_injective hr
  change Module.finrank f.functionFieldMap.hom.fieldRange _ = _
  rw [h]
  exact jMap_degree K p N hN ht e H hH

#print axioms jLineIso
#print axioms jLineIso_hom
#print axioms isIso_jMap_top
#print axioms toTopQuotient_comp_jMap
#print axioms toTopQuotient_modularJ
#print axioms toTopQuotient_degree

end
end IgusaAllTame
