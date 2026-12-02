import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
import TauCeti.AlgebraicGeometry.Curves.Category

/-! # The finite morphism to the projective line defined by a rational function -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace IgusaProjectiveJMap
noncomputable section

universe u

variable {K : Type u} [Field K] (C : RegularProperCurveCat K)

local notation "F" => C.toScheme.functionField

/-- A function of positive field degree on a curve is transcendental over the base field. -/
theorem transcendental_of_finrank_pos (z : F) (hz : 0 < Module.finrank K⟮z⟯ F) :
    Transcendental K z := by
  intro h
  let : FiniteDimensional K⟮z⟯ F := Module.finite_of_finrank_pos hz
  let : Algebra.IsAlgebraic K K⟮z⟯ := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  let : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.trans K K⟮z⟯ F
  have hF : IsFunctionField K F := Scheme.IsCurveOver.isFunctionField
  obtain ⟨w, hw⟩ := hF.exists_transcendental
  exact hw (Algebra.IsAlgebraic.isAlgebraic w)

variable (z : C.toScheme.functionField) (hz : Transcendental K z)

private def ratFuncPullback (z : F) (hz : Transcendental K z) : RatFunc K →ₐ[K] F :=
  K⟮z⟯.val.comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom

private theorem ratFuncPullback_coordinate : ratFuncPullback C z hz RatFunc.X = z := by
  exact RatFunc.algEquivOfTranscendental_X z hz

/-- The morphism to the actual projective line defined by the nonconstant function `z`. -/
def toProjectiveLine (z : F) (hz : Transcendental K z) : C.toScheme ⟶ projectiveLine K :=
  Scheme.homOfFunctionFieldAlgHom (k := K) (X := C.toScheme) (Y := projectiveLine K)
    (Scheme.IsCurveOver.valuationRing_stalk K C.toScheme)
    ((ratFuncPullback C z hz).comp (projectiveLine.functionFieldEquiv K).toAlgHom)

instance : IsDominant (toProjectiveLine C z hz) := by
  unfold toProjectiveLine
  infer_instance

instance : (toProjectiveLine C z hz).IsOver (Spec (.of K)) := by
  unfold toProjectiveLine
  infer_instance

instance : IsFinite (toProjectiveLine C z hz) := by
  let φ := ratFuncPullback C z hz
  let : Algebra (RatFunc K) F := φ.toRingHom.toAlgebra
  let : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hF : IsFunctionField K F := Scheme.IsCurveOver.isFunctionField
  let : Algebra.IsAlgebraic (RatFunc K) F :=
    IsFunctionField.isAlgebraic_of_isFunctionField (IsFunctionField.ratFunc K) hF
  let : Algebra.IsIntegral (RatFunc K) F := Algebra.IsAlgebraic.isIntegral
  have ht : Transcendental K (algebraMap (RatFunc K) F RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) F).injective).mpr RatFunc.transcendental_X
  let i := C.toScheme.isoTwoChartModel ht.ne_zero ht
  let f := twoChartModel.toProjectiveLine hF ht.ne_zero
  have h : i.hom ≫ f = toProjectiveLine C z hz := by
    refine (Scheme.eq_homOfFunctionFieldAlgHom_iff _ _ _).mpr ?_
    intro a
    obtain ⟨b, rfl⟩ := (projectiveLine.functionFieldEquiv K).symm.surjective a
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
    have hb : f.functionFieldMap ((projectiveLine.functionFieldEquiv K).symm b) =
        (twoChartModel.functionFieldEquiv ht).symm (algebraMap (RatFunc K) F b) := by
      exact (AlgEquiv.eq_symm_apply _).mpr
        (twoChartModel.functionFieldEquiv_functionFieldMap_toProjectiveLine hF ht.ne_zero b)
    rw [hb]
    exact (Scheme.functionFieldMap_isoTwoChartModel_hom C.toScheme ht.ne_zero ht _).trans
      (congrArg φ ((projectiveLine.functionFieldEquiv K).apply_symm_apply b).symm)
  rw [← h]
  infer_instance

private theorem toProjectiveLine_fieldMap :
    (toProjectiveLine C z hz).functionFieldMap =
      CommRingCat.ofHom (((ratFuncPullback C z hz).comp
        (projectiveLine.functionFieldEquiv K).toAlgHom).toRingHom) :=
  Scheme.functionFieldMap_homOfFunctionFieldAlgHom ..

/-- The pullback of the standard rational coordinate on the projective line is `z`. -/
@[simp] theorem toProjectiveLine_coordinate :
    (toProjectiveLine C z hz).functionFieldMap ((projectiveLine.functionFieldEquiv K).symm RatFunc.X) = z := by
  rw [toProjectiveLine_fieldMap C z hz]
  change ratFuncPullback C z hz ((projectiveLine.functionFieldEquiv K)
    ((projectiveLine.functionFieldEquiv K).symm RatFunc.X)) = z
  exact ((congrArg (ratFuncPullback C z hz) ((projectiveLine.functionFieldEquiv K).apply_symm_apply _))).trans
    (ratFuncPullback_coordinate C z hz)

/-- The function-field degree of the morphism agrees with the degree of the given function. -/
theorem toProjectiveLine_degree :
    Module.finrank (toProjectiveLine C z hz).functionFieldMap.hom.fieldRange F =
      Module.finrank K⟮z⟯ F := by
  have hr : Set.range (toProjectiveLine C z hz).functionFieldMap.hom = (K⟮z⟯ : Set F) := by
    change Set.range (toProjectiveLine C z hz).functionFieldMap = (K⟮z⟯ : Set F)
    rw [toProjectiveLine_fieldMap C z hz]
    let e := (projectiveLine.functionFieldEquiv K).trans (RatFunc.algEquivOfTranscendental z hz)
    change Set.range ((fun x : K⟮z⟯ => (x : F)) ∘ e) = _
    rw [Function.Surjective.range_comp e.surjective]
    exact Subtype.range_coe
  have h : (toProjectiveLine C z hz).functionFieldMap.hom.fieldRange = K⟮z⟯.toSubfield :=
    SetLike.coe_injective hr
  rw [h]
  rfl

#print axioms transcendental_of_finrank_pos
#print axioms toProjectiveLine
#print axioms instIsFiniteToProjectiveLine
#print axioms toProjectiveLine_coordinate
#print axioms toProjectiveLine_degree

end
end IgusaProjectiveJMap
