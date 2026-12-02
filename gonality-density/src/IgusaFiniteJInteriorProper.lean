import IgusaFiniteJInteriorHesse
import IgusaProperTameDescent
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine

/-! # The finite-j open in the actual smooth proper marked component -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaAuxiliaryOrdinary IgusaProperTameDescent

namespace IgusaFiniteJInterior
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] (T : Mark K p N)

local notation "Y" => properBase T
local notation "i" => Compactification.j (tameCompactification T)
local notation "a" => projectiveLine.polynomialChartι K 0
local notation "𝓢" => Spec (CommRingCat.of K)

private instance properBase_curve : (Y).IsCurveOver K where
  topologicalKrullDim_eq_one := by
    let : SmoothOfRelativeDimension 1 (tameCompactification T).p :=
      componentCompactification_smooth K N T.tame T.fine T.point
    exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension (tameCompactification T).p
  toIsProper := inferInstanceAs (IsProper (tameCompactification T).p)

private instance properBase_dvr (y : CodimensionOnePoint (Y)) :
    IsDiscreteValuationRing ((Y).presheaf.stalk (y : (Y))) := by
  let : SmoothOfRelativeDimension 1 (tameCompactification T).p :=
    componentCompactification_smooth K N T.tame T.fine T.point
  let : Smooth ((Y) ↘ 𝓢) := SmoothOfRelativeDimension.smooth 1 (tameCompactification T).p
  exact isDiscreteValuationRing_stalk_of_smooth K y

private instance interior_over : (i).IsOver 𝓢 := ⟨(tameCompactification T).obj.ι_π⟩

private instance affineJ_chart_over : (affineJ T ≫ a).IsOver 𝓢 := by
  constructor
  rw [Category.assoc, projectiveLine.polynomialChartι_over]
  exact sectionMap_over T.base (show Γ(T.base, ⊤) from (markedFamily T).curve.j)

private def genericToInterior : Spec (Y).functionField ⟶ T.base :=
  Spec.map (CommRingCat.ofHom (i).functionFieldEquiv.symm.toRingHom) ≫
    T.base.fromSpecStalk (genericPoint T.base)

omit [Fact p.Prime] [CharP K p] in
private theorem genericToInterior_comp :
    genericToInterior T ≫ i = (Y).fromSpecStalk (genericPoint (Y)) := by
  rw [genericToInterior, Category.assoc, ← (i).SpecMap_functionFieldMap_fromSpecStalk,
    ← Category.assoc, ← Spec.map_comp]
  have h : (i).functionFieldMap ≫ CommRingCat.ofHom (i).functionFieldEquiv.symm.toRingHom = 𝟙 _ := by
    ext z
    exact (i).functionFieldEquiv.symm_apply_apply z
  rw [h, Spec.map_id, Category.id_comp]

omit [Fact p.Prime] [CharP K p] in
private theorem genericJ_over :
    (genericToInterior T ≫ (affineJ T ≫ a)) ≫ (projectiveLine K ↘ 𝓢) =
      (Y).fromSpecStalk (genericPoint (Y)) ≫ (Y ↘ 𝓢) := by
  rw [Category.assoc, HomIsOver.comp_over (f := affineJ T ≫ a)]
  rw [← HomIsOver.comp_over (f := i), ← Category.assoc, genericToInterior_comp]

/-- The extension of the modular interior's j-map to its actual smooth proper model. -/
def properAffineJExtension : (Y) ⟶ projectiveLine K :=
  Scheme.homOfFunctionField (S := 𝓢)
    (Scheme.IsCurveOver.valuationRing_stalk K (Y))
    (genericToInterior T ≫ (affineJ T ≫ a)) (genericJ_over T)

instance : (properAffineJExtension T).IsOver 𝓢 := by
  unfold properAffineJExtension
  infer_instance

omit [Fact p.Prime] [CharP K p] in
/-- The proper extension restricts to the universal elliptic family's affine j-map. -/
@[reassoc] theorem properAffineJExtension_comp :
    i ≫ properAffineJExtension T = affineJ T ≫ a := by
  apply ext_of_isDominant_of_isSeparated' 𝓢 (T.base.fromSpecStalk (genericPoint T.base))
  rw [← Category.assoc, ← (i).SpecMap_functionFieldMap_fromSpecStalk, Category.assoc]
  unfold properAffineJExtension
  rw [Scheme.fromSpecStalk_homOfFunctionField, genericToInterior]
  simp only [← Category.assoc]
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (i).functionFieldEquiv.symm.toRingHom ≫ (i).functionFieldMap = 𝟙 _ := by
    ext z
    exact (i).functionFieldEquiv.apply_symm_apply z
  rw [h, Spec.map_id]
  exact congrArg (fun q : Spec T.base.functionField ⟶ T.base => (q ≫ affineJ T) ≫ a)
    (Category.id_comp (T.base.fromSpecStalk (genericPoint T.base)))

/-- The canonical map from the marked interior into the inverse image of the
standard affine j-chart. -/
def interiorToFiniteJ : T.base ⟶ pullback (properAffineJExtension T) a :=
  pullback.lift i (affineJ T) (properAffineJExtension_comp T)

/-- The marked modular interior is exactly the affine-j preimage in its smooth proper model. -/
theorem isIso_interiorToFiniteJ : IsIso (interiorToFiniteJ T) := by
  let f := interiorToFiniteJ T
  let g := properAffineJExtension T
  let P := pullback g a
  let q : P ⟶ Spec (.of K[X]) := pullback.snd g a
  let r : P ⟶ (Y) := pullback.fst g a
  have hr : f ≫ r = i := pullback.lift_fst _ _ _
  have hq : f ≫ q = affineJ T := pullback.lift_snd _ _ _
  have : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion (pullback.fst g a))
  have : IsOpenImmersion (f ≫ r) := hr.symm ▸ inferInstanceAs (IsOpenImmersion (i))
  have : IsOpenImmersion f := IsOpenImmersion.of_comp f r
  have : IsProper (g ≫ (projectiveLine K ↘ 𝓢)) := by
    rw [HomIsOver.comp_over]
    exact inferInstanceAs (IsProper (tameCompactification T).p)
  have : IsProper g := IsProper.of_comp g (projectiveLine K ↘ 𝓢)
  have : IsSeparated q := inferInstanceAs (IsSeparated (pullback.snd g a))
  have : IsFinite (f ≫ q) := hq.symm ▸ isFinite_affineJ T
  have : IsProper f := IsProper.of_comp f q
  have : Nonempty P := ⟨f (genericPoint T.base)⟩
  have : IsIntegral P := isIntegral_of_isOpenImmersion r
  have : IsDominant f := isDominant_of_isOpenImmersion f
  have hc : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hs : Set.range f = Set.univ := hc.closure_eq.symm.trans f.denseRange.closure_range
  have : Surjective f := ⟨Set.range_eq_univ.mp hs⟩
  exact IsOpenImmersion.isIso f

/-- The points of the marked interior are exactly the points at finite j. -/
theorem range_interior_eq_preimage_finiteJ :
    Set.range i = (properAffineJExtension T) ⁻¹' Set.range a := by
  let f := interiorToFiniteJ T
  let r := pullback.fst (properAffineJExtension T) a
  let : IsIso f := isIso_interiorToFiniteJ T
  have h : f ≫ r = i := pullback.lift_fst _ _ _
  rw [← h]
  change Set.range (r ∘ f) = _
  rw [Function.Surjective.range_comp f.surjective]
  exact IsOpenImmersion.range_pullbackFst a (properAffineJExtension T)

#print axioms properAffineJExtension
#print axioms properAffineJExtension_comp
#print axioms isIso_interiorToFiniteJ
#print axioms range_interior_eq_preimage_finiteJ

end
end IgusaFiniteJInterior
