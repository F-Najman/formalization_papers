import IgusaChartDifferentPlace
import IgusaStalkPlace
import IgusaDiscDescent
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.RingTheory.Localization.FiniteFree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein

/-!
# Reading a local chart different at the actual scheme place
-/

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open scoped nonZeroDivisors

namespace IgusaDifferentPlace

noncomputable section

universe u

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section LocalModel

variable {X : Scheme.{u}} [IsIntegral X]
  {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (j : Spec (.of R) ⟶ X) [IsDominant j] [IsPreimmersion j]

/-- A dominant local DVR chart identifies the actual stalk with the chart ring. -/
def stalkRingEquivLocalModel : X.presheaf.stalk (j (closedPoint R)) ≃+* R :=
  let _ := IgusaStalkPlace.stalkIso j
  (asIso (Scheme.stalkClosedPointTo j)).commRingCatIsoToRingEquiv

/-- The stalk at the closed point of a dominant local DVR chart is a DVR. -/
theorem stalk_isDiscreteValuationRing_of_localModel :
    IsDiscreteValuationRing (X.presheaf.stalk (j (closedPoint R))) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (stalkRingEquivLocalModel j).symm

/-- The embedding of the chart ring into the actual function field. -/
def localModelToFunctionField : R →+* X.functionField :=
  (algebraMap (X.presheaf.stalk (j (closedPoint R))) X.functionField).comp
    (stalkRingEquivLocalModel j).symm.toRingHom

/-- The actual function field is the fraction field of the chart. -/
theorem isFractionRing_localModel :
    let _ := (localModelToFunctionField j).toAlgebra
    IsFractionRing R X.functionField :=
  (IsFractionRing.isFractionRing_iff_of_base_ringEquiv X.functionField
    (stalkRingEquivLocalModel j)).mp
    inferInstance

private theorem specMap_localModelToFunctionField :
    Spec.map (CommRingCat.ofHom (localModelToFunctionField j)) ≫ j =
      X.fromSpecStalk (genericPoint X) := by
  let _ := IgusaStalkPlace.stalkIso j
  let i := Scheme.stalkClosedPointTo j
  let x := j (closedPoint R)
  let a : X.presheaf.stalk x ⟶ X.functionField :=
    CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)
  have hj : Spec.map i ≫ X.fromSpecStalk x = j :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk j
  have hi : i ≫ CommRingCat.ofHom (localModelToFunctionField j) = a := by
    change i ≫ (inv i ≫ a) = a
    rw [IsIso.hom_inv_id_assoc]
  calc
    _ = Spec.map (CommRingCat.ofHom (localModelToFunctionField j)) ≫
        (Spec.map i ≫ X.fromSpecStalk x) := congrArg (_ ≫ ·) hj.symm
    _ = Spec.map a ≫ X.fromSpecStalk x := by rw [← Spec.map_comp_assoc, hi]
    _ = _ := X.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec X).specializes trivial)

end LocalModel

section Compatibility

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  {B C : Type u} [CommRing B] [CommRing C] [IsDomain B] [IsDomain C]
  [IsDiscreteValuationRing B] [IsDiscreteValuationRing C] [Algebra B C]
  (f : X ⟶ Y) [IsDominant f]
  (jB : Spec (.of B) ⟶ Y) [IsDominant jB] [IsPreimmersion jB]
  (jC : Spec (.of C) ⟶ X) [IsDominant jC] [IsPreimmersion jC]

/-- A commutative local chart square gives the scalar compatibility with the actual
scheme pullback on function fields. -/
theorem localModelToFunctionField_comp
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB) :
    (localModelToFunctionField jC).comp (algebraMap B C) =
      f.functionFieldMap.hom.comp (localModelToFunctionField jB) := by
  let b := CommRingCat.ofHom (localModelToFunctionField jB)
  let c := CommRingCat.ofHom (localModelToFunctionField jC)
  let a := CommRingCat.ofHom (algebraMap B C)
  have hB := specMap_localModelToFunctionField jB
  have hC := specMap_localModelToFunctionField jC
  change Spec.map b ≫ jB = _ at hB
  change Spec.map c ≫ jC = _ at hC
  have he : a ≫ c = b ≫ f.functionFieldMap := by
    apply Spec.map_inj.mp
    apply (cancel_mono jB).mp
    calc
      _ = Spec.map c ≫ (Spec.map a ≫ jB) := Spec.map_comp_assoc _ _ _
      _ = Spec.map c ≫ (jC ≫ f) := congrArg (Spec.map c ≫ ·) h.symm
      _ = X.fromSpecStalk (genericPoint X) ≫ f := by rw [← Category.assoc, hC]
      _ = Spec.map f.functionFieldMap ≫ Y.fromSpecStalk (genericPoint Y) :=
        f.SpecMap_functionFieldMap_fromSpecStalk.symm
      _ = _ := by rw [← hB, Spec.map_comp_assoc]
  exact congrArg CommRingCat.Hom.hom he

/-- Separability of the fraction extension of the two DVR charts implies
separability for the actual pullback on function fields. -/
theorem functionField_isSeparable_of_localModel
    [Module.IsTorsionFree B C]
    [Algebra.IsSeparable (FractionRing B) (FractionRing C)]
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB) :
    let _ := f.functionFieldMap.hom.toAlgebra
    Algebra.IsSeparable Y.functionField X.functionField := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := (localModelToFunctionField jB).toAlgebra
  let _ := (localModelToFunctionField jC).toAlgebra
  let _ := isFractionRing_localModel jB
  let _ := isFractionRing_localModel jC
  let eB := FractionRing.algEquiv B Y.functionField
  let eC := FractionRing.algEquiv C X.functionField
  apply Algebra.IsSeparable.of_equiv_equiv eB.toRingEquiv eC.toRingEquiv
  apply IsFractionRing.ringHom_ext (A := B)
  intro x
  change algebraMap Y.functionField X.functionField (eB (algebraMap B (FractionRing B) x)) =
    eC (algebraMap (FractionRing B) (FractionRing C) (algebraMap B (FractionRing B) x))
  rw [eB.commutes, ← IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing C),
    IsScalarTower.algebraMap_apply B C (FractionRing C), eC.commutes]
  exact (RingHom.congr_fun (localModelToFunctionField_comp f jB jC h) x).symm

/-- Finiteness of the local DVR model implies finite-dimensionality for the
actual extension of function fields. -/
theorem finiteDimensional_functionField_of_localModel
    [Module.Finite B C] [Module.IsTorsionFree B C]
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB) :
    let _ := f.functionFieldMap.hom.toAlgebra
    FiniteDimensional Y.functionField X.functionField := by
  let F := Y.functionField
  let L := X.functionField
  let _ : Algebra F L := f.functionFieldMap.hom.toAlgebra
  let _ : Algebra B F := (localModelToFunctionField jB).toAlgebra
  let _ : Algebra C L := (localModelToFunctionField jC).toAlgebra
  let _ : Algebra B L := ((localModelToFunctionField jC).comp (algebraMap B C)).toAlgebra
  let _ : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq fun b ↦
    RingHom.congr_fun (localModelToFunctionField_comp f jB jC h) b
  let _ : IsFractionRing B F := isFractionRing_localModel jB
  let _ : IsFractionRing C L := isFractionRing_localModel jC
  let _ : Module.Free B C := inferInstance
  exact IsFractionRing.finite_of_free B C L F

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))]

/-- The extension of function fields induced by a morphism over k is a scalar
tower over k. -/
theorem functionField_isScalarTower_of_isOver :
    let _ := f.functionFieldMap.hom.toAlgebra
    IsScalarTower k Y.functionField X.functionField := by
  let _ := f.functionFieldMap.hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a ↦ (f.functionFieldMap_algebraMap k a).symm

/-- At the actual scheme place of the upper chart's closed point, the different
exponent is the power of the maximal ideal in the algebraic chart different. -/
theorem differentExponent_toPlace_eq_of_localModel
    [Module.Finite B C] [Module.IsTorsionFree B C]
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB)
    (hsep : let _ := f.functionFieldMap.hom.toAlgebra
      Algebra.IsSeparable Y.functionField X.functionField)
    {d : ℕ} (hd : differentIdeal B C = maximalIdeal C ^ d) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := functionField_isScalarTower_of_isOver f k
    let _ := finiteDimensional_functionField_of_localModel f jB jC h
    let _ := hsep
    let _ := stalk_isDiscreteValuationRing_of_localModel jC
    Place.differentExponent k Y.functionField (X.toPlace (k := k) (jC (closedPoint C))) = d := by
  let F := Y.functionField
  let L := X.functionField
  let _ : Algebra F L := f.functionFieldMap.hom.toAlgebra
  let _ : Algebra.IsSeparable F L := hsep
  let _ : IsScalarTower k F L := functionField_isScalarTower_of_isOver f k
  let _ : Algebra B F := (localModelToFunctionField jB).toAlgebra
  let _ : Algebra C L := (localModelToFunctionField jC).toAlgebra
  let _ : Algebra B L := ((localModelToFunctionField jC).comp (algebraMap B C)).toAlgebra
  let _ : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq fun b ↦
    RingHom.congr_fun (localModelToFunctionField_comp f jB jC h) b
  let _ : IsFractionRing B F := isFractionRing_localModel jB
  let _ : IsFractionRing C L := isFractionRing_localModel jC
  let _ : FiniteDimensional F L := finiteDimensional_functionField_of_localModel f jB jC h
  let x := jC (closedPoint C)
  let _ : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    stalk_isDiscreteValuationRing_of_localModel jC
  have hc : ∀ c : C, algebraMap C L c ∈ (X.toPlace (k := k) x).integers := fun c ↦
    X.algebraMap_stalk_mem_toPlace_integers x ((stalkRingEquivLocalModel jC).symm c)
  exact differentExponent_eq_of_finite_dvr (B := B) (C := C) k F (X.toPlace (k := k) x) hc hd

/-- The different exponent conclusion with separability supplied on the canonical
fraction fields of the two DVRs. -/
theorem differentExponent_toPlace_eq_of_localFractionRings
    [Module.Finite B C] [Module.IsTorsionFree B C]
    [Algebra.IsSeparable (FractionRing B) (FractionRing C)]
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB)
    {d : ℕ} (hd : differentIdeal B C = maximalIdeal C ^ d) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := functionField_isScalarTower_of_isOver f k
    let _ := finiteDimensional_functionField_of_localModel f jB jC h
    let _ := functionField_isSeparable_of_localModel f jB jC h
    let _ := stalk_isDiscreteValuationRing_of_localModel jC
    Place.differentExponent k Y.functionField (X.toPlace (k := k) (jC (closedPoint C))) = d :=
  differentExponent_toPlace_eq_of_localModel f jB jC k h
    (functionField_isSeparable_of_localModel f jB jC h) hd

/-- The actual scheme place is totally ramified when the lower DVR has algebraically
closed residue field. -/
theorem isTotallyRamified_toPlace_of_localModel
    [Module.Finite B C] [Module.IsTorsionFree B C] [IsAlgClosed (ResidueField B)]
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := functionField_isScalarTower_of_isOver f k
    let _ := stalk_isDiscreteValuationRing_of_localModel jC
    (X.toPlace (k := k) (jC (closedPoint C))).IsTotallyRamified Y.functionField := by
  let F := Y.functionField
  let L := X.functionField
  let _ : Algebra F L := f.functionFieldMap.hom.toAlgebra
  let _ : IsScalarTower k F L := functionField_isScalarTower_of_isOver f k
  let _ : Algebra B F := (localModelToFunctionField jB).toAlgebra
  let _ : Algebra C L := (localModelToFunctionField jC).toAlgebra
  let _ : Algebra B L := ((localModelToFunctionField jC).comp (algebraMap B C)).toAlgebra
  let _ : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq fun b ↦
    RingHom.congr_fun (localModelToFunctionField_comp f jB jC h) b
  let _ : IsFractionRing B F := isFractionRing_localModel jB
  let _ : IsFractionRing C L := isFractionRing_localModel jC
  let _ : FiniteDimensional F L := finiteDimensional_functionField_of_localModel f jB jC h
  let x := jC (closedPoint C)
  let _ : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    stalk_isDiscreteValuationRing_of_localModel jC
  have hc : ∀ c : C, algebraMap C L c ∈ (X.toPlace (k := k) x).integers := fun c ↦
    X.algebraMap_stalk_mem_toPlace_integers x ((stalkRingEquivLocalModel jC).symm c)
  change Place.ramificationIdx F (X.toPlace (k := k) x) = Module.finrank F L
  rw [ramificationIdx_eq_dvr (B := B) (C := C) k F (X.toPlace (k := k) x) hc,
    (IgusaDiscDescent.geometric_ramification (A := B) C).1,
    IsFractionRing.finrank_eq B F C L]

/-- At the actual scheme place of a local DVR model with algebraically closed
base residue field, the extension is totally ramified and has the given different. -/
theorem toPlace_totallyRamified_and_differentExponent_of_localFractionRings
    [Module.Finite B C] [Module.IsTorsionFree B C] [IsAlgClosed (ResidueField B)]
    [Algebra.IsSeparable (FractionRing B) (FractionRing C)]
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB)
    {d : ℕ} (hd : differentIdeal B C = maximalIdeal C ^ d) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := functionField_isScalarTower_of_isOver f k
    let _ := finiteDimensional_functionField_of_localModel f jB jC h
    let _ := functionField_isSeparable_of_localModel f jB jC h
    let _ := stalk_isDiscreteValuationRing_of_localModel jC
    let P := X.toPlace (k := k) (jC (closedPoint C))
    P.IsTotallyRamified Y.functionField ∧ P.differentExponent k Y.functionField = d :=
  ⟨isTotallyRamified_toPlace_of_localModel f jB jC k h,
    differentExponent_toPlace_eq_of_localFractionRings f jB jC k h hd⟩

/-- The actual place at the upper chart's closed point restricts to the actual
place at the lower chart's closed point. -/
theorem restrict_toPlace_eq_of_localModel
    [Module.Finite B C] [Module.IsTorsionFree B C]
    (h : jC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ jB) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := functionField_isScalarTower_of_isOver f k
    let _ := finiteDimensional_functionField_of_localModel f jB jC h
    let _ := stalk_isDiscreteValuationRing_of_localModel jB
    let _ := stalk_isDiscreteValuationRing_of_localModel jC
    (X.toPlace (k := k) (jC (closedPoint C))).restrict k Y.functionField =
      Y.toPlace (k := k) (jB (closedPoint B)) := by
  let F := Y.functionField
  let L := X.functionField
  let _ : Algebra F L := f.functionFieldMap.hom.toAlgebra
  let _ : IsScalarTower k F L := functionField_isScalarTower_of_isOver f k
  let _ : Algebra B F := (localModelToFunctionField jB).toAlgebra
  let _ : Algebra C L := (localModelToFunctionField jC).toAlgebra
  let _ : Algebra B L := ((localModelToFunctionField jC).comp (algebraMap B C)).toAlgebra
  let _ : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq fun b ↦
    RingHom.congr_fun (localModelToFunctionField_comp f jB jC h) b
  let _ : IsFractionRing B F := isFractionRing_localModel jB
  let _ : FiniteDimensional F L := finiteDimensional_functionField_of_localModel f jB jC h
  let x := jC (closedPoint C)
  let y := jB (closedPoint B)
  let _ : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    stalk_isDiscreteValuationRing_of_localModel jC
  let _ : IsDiscreteValuationRing (Y.presheaf.stalk y) :=
    stalk_isDiscreteValuationRing_of_localModel jB
  let P := X.toPlace (k := k) x
  let Q := Y.toPlace (k := k) y
  have hc : ∀ c : C, algebraMap C L c ∈ P.integers := fun c ↦
    X.algebraMap_stalk_mem_toPlace_integers x ((stalkRingEquivLocalModel jC).symm c)
  have hy : ∀ b : B, algebraMap B F b ∈ Q.integers := fun b ↦
    Y.algebraMap_stalk_mem_toPlace_integers y ((stalkRingEquivLocalModel jB).symm b)
  have hr : ∀ b : B, algebraMap B F b ∈ (P.restrict k F).integers :=
    Place.algebraMap_mem_integers_restrict k F P hc
  change P.restrict k F = Q
  apply Place.ext
  rw [← (P.restrict k F).valuation_center hr, ← Q.valuation_center hy]
  congr 1
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [center_asIdeal_eq_maximalIdeal _ hr, center_asIdeal_eq_maximalIdeal _ hy]

#print axioms restrict_toPlace_eq_of_localModel
#print axioms toPlace_totallyRamified_and_differentExponent_of_localFractionRings
#print axioms differentExponent_toPlace_eq_of_localFractionRings

end Compatibility

end

end IgusaDifferentPlace
