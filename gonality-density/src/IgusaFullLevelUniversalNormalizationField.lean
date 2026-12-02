import IgusaFullLevelUniversalNormalizationComparison
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField

/-!
# Function fields of the proper normalization
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable {K : Type u} [Field K] {X S Y : Scheme.{u}}
  [IsIntegral X] [IsIntegral S] [IsIntegral Y] [QuasiSeparatedSpace Y]
  (m : X ⟶ Spec (.of K)) [LocallyOfFiniteType m]
  (f : X ⟶ S) [IsFinite f] [Surjective f] (j : S ⟶ Y) [IsOpenImmersion j]

include m in
/-- The proper normalized curve has the function field of the affine cover, compatibly
with restriction from the proper base. -/
theorem coverNormalization_functionFieldIso :
    ∃ e : X.functionField ≅ (coverNormalization f j).functionField,
      (f ≫ j).functionFieldMap ≫ e.hom = (coverNormalizationMap f j).functionFieldMap := by
  let a := X.fromSpecStalk (genericPoint X)
  let n := a.fromNormalization
  let e := coverNormalizationInterior f j
  let q := coverNormalizationMap f j
  have : IsFinite n := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType m
  have : IsNormalScheme a.normalization := isNormalScheme_normalization_of_field a
  have : QuasiCompact a.toNormalization := quasiCompact_of_noetherianSpace_source _
  have : IsDominant a.toNormalization := inferInstance
  have : IrreducibleSpace a.normalization := a.toNormalization.irreducibleSpace_of_isDominant
  have : IsIntegral a.normalization :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩
  have : IsModification n := inferInstanceAs (IsModification a.fromNormalization)
  have : IsDominant n := inferInstance
  have : IsIso n.functionFieldMap := IsModification.isIso_functionFieldMap n
  have : IsOpenImmersion e := coverNormalizationInterior_open f j
  have : IsDominant e := isDominant_of_isOpenImmersion e
  have : IsDominant q := inferInstanceAs (IsDominant (coverNormalizationMap f j))
  have eq : e ≫ q = n ≫ f ≫ j := by
    rw [← Category.assoc n f j]
    exact (coverNormalizationInterior_isPullback f j).w
  have eqField (t : a.normalization ⟶ Y) (ht : e ≫ q = t) [IsDominant t] :
      (e ≫ q).functionFieldMap = t.functionFieldMap := by
    subst t
    rfl
  have eqPullback : q.functionFieldMap ≫ e.functionFieldMap =
      (f ≫ j).functionFieldMap ≫ n.functionFieldMap :=
    (Scheme.Hom.functionFieldMap_comp e q).symm.trans
      ((eqField (n ≫ (f ≫ j)) eq).trans (Scheme.Hom.functionFieldMap_comp n (f ≫ j)))
  let isoN := asIso n.functionFieldMap
  let isoE := asIso e.functionFieldMap
  refine ⟨isoN ≪≫ isoE.symm, ?_⟩
  apply (cancel_mono isoE.hom).mp
  change ((f ≫ j).functionFieldMap ≫ n.functionFieldMap ≫ isoE.inv) ≫ isoE.hom =
    q.functionFieldMap ≫ e.functionFieldMap
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, eqPullback]

#print axioms coverNormalization_functionFieldIso

end

end IgusaFullLevelUniversal
