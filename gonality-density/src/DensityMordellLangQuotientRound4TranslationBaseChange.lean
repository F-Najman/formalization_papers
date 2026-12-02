import DensityMordellLangQuotientRound4SliceRelation
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Translations and finite étale base change of subgroup actions
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u v u' v'

section Categorical

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
    {C J T : D} [GrpObj C] [GrpObj J]

set_option backward.isDefEq.respectTransparency false in
/-- Translation on the subgroup coordinate intertwines the action map
with the corresponding ambient translation. -/
theorem cosetSliceAction_translate (i : C ⟶ J) [IsMonHom i] (t : T ⟶ J)
    (c : 𝟙_ D ⟶ C) :
    ((leftTranslation c).hom ▷ T) ≫ cosetSliceAction i t =
      cosetSliceAction i t ≫ (leftTranslation (c ≫ i)).hom := by
  calc
    ((leftTranslation c).hom ▷ T) ≫ cosetSliceAction i t =
        ((toUnit (C ⊗ T) ≫ c ≫ i) * (fst C T ≫ i)) * (snd C T ≫ t) := by
      rw [cosetSliceAction, MonObj.comp_mul, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
        ← Category.assoc (fst C T), comp_leftTranslation_hom, MonObj.mul_comp, Category.assoc]
    _ = _ := by rw [comp_leftTranslation_hom, cosetSliceAction, ← _root_.mul_assoc]

variable {D' : Type u'} [Category.{v'} D'] [CartesianMonoidalCategory D']
    (F : D ⥤ D') [F.Monoidal]

set_option backward.isDefEq.respectTransparency false in
/-- The product comparison identifies the subgroup action before and after a
Cartesian monoidal base change. -/
theorem prodComparison_comp_cosetSliceAction (i : C ⟶ J) (t : T ⟶ J) :
    letI : GrpObj (F.obj C) := Functor.grpObjObj
    letI : GrpObj (F.obj J) := Functor.grpObjObj
    CartesianMonoidalCategory.prodComparison F C T ≫ cosetSliceAction (F.map i) (F.map t) =
      F.map (cosetSliceAction i t) := by
  let : GrpObj (F.obj C) := Functor.grpObjObj
  let : GrpObj (F.obj J) := Functor.grpObjObj
  rw [cosetSliceAction, MonObj.comp_mul, CartesianMonoidalCategory.prodComparison_fst_assoc,
    CartesianMonoidalCategory.prodComparison_snd_assoc, ← F.map_comp, ← F.map_comp, ← F.map_mul]

end Categorical

set_option backward.isDefEq.respectTransparency false in
/-- The residue-field point above a closed point of a scheme locally of finite
type in characteristic zero lies over a finite étale extension of the ground field. -/
theorem etale_fromSpecResidueField_comp_of_isClosed {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed {x}) : Etale (X.fromSpecResidueField x ≫ f) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hFin : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f)
  rw [← hφ] at hFin ⊢
  have hφFin := (IsFinite.SpecMap_iff φ).mp hFin
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  let := φ.hom.toAlgebra
  have : Module.Finite k (X.residueField x) := hφFin
  exact TauCeti.algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, inferInstance⟩

#print axioms cosetSliceAction_translate
#print axioms prodComparison_comp_cosetSliceAction
#print axioms etale_fromSpecResidueField_comp_of_isClosed

end
end GonalityDensity
