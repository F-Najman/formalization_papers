import GeometricGonalitySpecialization
import DensityProjectiveDivisorRepresentative
import IgusaTameConnectedLift

/-! # Descent of a gonal pencil over an algebraically closed constant field -/
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open GonalityDensity GonalitySpecialization

namespace Theorem12
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k K : Type u} [Field k] [Field K] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]

local notation "F" => (C ↘ Spec (CommRingCat.of k))

private theorem exists_divisor_rep {X : Scheme.{u}} (j : X ⟶ projectiveLine k) [IsFinite j]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (he : j ≫ (projectiveLine k ↘ Spec (.of k)) = f) (d : ℕ) :
    ∃ H : Over (Spec (.of k)), IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) := by
  subst f
  exact ⟨finiteToProjectiveDegreeDivisorScheme k j d, inferInstance,
    ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy k j d⟩⟩

/-- A pencil over an arbitrary coefficient extension supplies one of at most the
same degree over a finite extension of the original field. -/
theorem exists_finite_extension_gonality_le
    (j : C ⟶ projectiveLine k) [IsFinite j] [j.IsOver (Spec (.of k))]
    (a : Spec (.of K) ⟶ Spec (.of k)) :
    ∃ (L : Type u) (_ : Field L) (b : Spec (.of L) ⟶ Spec (.of k)), IsFinite b ∧
      fieldMorphismGonality (pullback.fst b F) ≤ fieldMorphismGonality (pullback.fst a F) := by
  let d := fieldMorphismGonality (pullback.fst a F)
  obtain ⟨H, hH, ⟨r⟩⟩ := exists_divisor_rep j F HomIsOver.comp_over d
  obtain ⟨D,hD⟩ := exists_relativeGonalityDivisor_two_sections F a
  let v : Over.mk a ⟶ H := r.homEquiv.symm D
  let x : H.left := v.left (default : Spec (.of K))
  let q := pullback.fst H.hom F
  let Lᵤ := effectiveDivisorAssociatedLineBundle F (r.homEquiv (𝟙 H))
  let h₀ := fiberCohomologyFinrank Lᵤ.obj q 0
  let Z := h₀ ⁻¹' Set.Ici (2:ℕ)
  have hx : x ∈ Z := by
    have h := fiberCohomologyFinrank_universalDivisor_at_field F r v
    change h₀ x = _ at h
    rw [show r.homEquiv v = D from r.homEquiv.apply_symm_apply D] at h
    exact hD.trans_eq h.symm
  have : Smooth F := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : CompactSpace H.left := QuasiCompact.compactSpace_of_compactSpace H.hom
  have hclosed : IsClosed Z :=
    (upperSemicontinuous_fiberCohomologyFinrank_of_finite_to_projectiveLine_baseChange j
      (IsPullback.of_hasPullback H.hom F).flip Lᵤ 0).isClosed_preimage 2
  obtain ⟨y,hy,hyc⟩ := hclosed.exists_closed_singleton ⟨x,hx⟩
  let Ω := H.left.residueField y
  let w := H.left.fromSpecResidueField y
  let b := w ≫ H.hom
  let u : Over.mk b ⟶ H := Over.homMk w rfl
  have : IsClosedImmersion w := isClosed_singleton_iff_isClosedImmersion.mp hyc
  have hb : IsFinite b := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (inferInstanceAs (LocallyOfFiniteType (w ≫ H.hom)))
  refine ⟨Ω, inferInstance, b, hb, ?_⟩
  let Y := pullback b F
  let p := pullback.fst b F
  let : Y.Over (Spec (.of Ω)) := ⟨p⟩
  let : (pullback (Over.mk b).hom F).Over (Spec (.of Ω)) := ⟨p⟩
  have : IsProper (Y ↘ Spec (.of Ω)) := inferInstanceAs (IsProper p)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of Ω)) := inferInstanceAs (SmoothOfRelativeDimension 1 p)
  have : Smooth (Y ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : GeometricallyIntegral (Y ↘ Spec (.of Ω)) := inferInstanceAs (GeometricallyIntegral p)
  have : Y.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω Y
  let E := r.homEquiv u
  let L := effectiveDivisorAssociatedLineBundle F E
  have hRank := fiberCohomologyFinrank_universalDivisor_at_field F r u
  change h₀ (w default) = Module.finrank Ω (Cohomology L.obj 0) at hRank
  rw [show w default = y from H.left.fromSpecResidueField_apply y _] at hRank
  have h₂ : 2 ≤ Module.finrank Ω (Cohomology L.obj 0) := (show 2 ≤ h₀ y from hy).trans_eq hRank
  have : IsRegular Y := IsRegular.of_smooth p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : Y.IsSeparated := Scheme.IsSeparated.of_isSeparated p
  have hd := gonality_le_eulerDegree_of_two_sections Ω
    (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := Ω) (X := Y)) L h₂
  have he : L.eulerDegree Ω = (d:ℤ) := relativeDivisorAssociatedLineBundle_eulerDegree_at_field F b E
  rw [he] at hd
  change gonality Ω Y.functionField ≤ d
  exact_mod_cast hd


/-- Extending an algebraically closed constant field preserves gonality. -/
theorem gonality_constant_extension [IsAlgClosed k]
    (j : C ⟶ projectiveLine k) [IsFinite j] [j.IsOver (Spec (.of k))]
    (a : Spec (.of K) ⟶ Spec (.of k)) :
    fieldMorphismGonality (pullback.fst a F) = fieldMorphismGonality F := by
  apply le_antisymm (fieldMorphismGonality_le_of_isPullback (IsPullback.of_hasPullback a F).flip)
  obtain ⟨L,_,b,hb,h⟩ := exists_finite_extension_gonality_le j a
  obtain ⟨φ,rfl⟩ := Spec.map_surjective b
  let := φ.hom.toAlgebra
  have : Module.Finite k L := (IsFinite.SpecMap_iff φ).mp hb
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective _).mpr
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  rwa [fieldMorphismGonality_eq_of_isPullback_iso (IsPullback.of_hasPullback _ F).flip] at h

private theorem exists_finite_pencil :
    ∃ j : C ⟶ projectiveLine k, IsFinite j ∧ j.IsOver (Spec (.of k)) := by
  have : Smooth F := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton F
  have : IsRegular C := IsRegular.of_smooth F
  have : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := C)
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := hF.finiteDimensional_adjoin hx
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  exact ⟨(C.isoTwoChartModel (hX ▸ hx.ne_zero) (hX ▸ hx)).hom ≫
    twoChartModel.toProjectiveLine hF (hX ▸ hx.ne_zero), inferInstance, inferInstance⟩

theorem exists_finite_extension_gonality_le_of_smoothProper (a : Spec (.of K) ⟶ Spec (.of k)) :
    ∃ (L : Type u) (_ : Field L) (b : Spec (.of L) ⟶ Spec (.of k)), IsFinite b ∧
      fieldMorphismGonality (pullback.fst b F) ≤ fieldMorphismGonality (pullback.fst a F) := by
  obtain ⟨j,_,_⟩ := exists_finite_pencil (C := C) (k := k)
  exact exists_finite_extension_gonality_le j a

theorem gonality_constant_extension_of_smoothProper [IsAlgClosed k]
    (a : Spec (.of K) ⟶ Spec (.of k)) :
    fieldMorphismGonality (pullback.fst a F) = fieldMorphismGonality F := by
  obtain ⟨j,_,_⟩ := exists_finite_pencil (C := C) (k := k)
  exact gonality_constant_extension j a

#print axioms exists_finite_extension_gonality_le_of_smoothProper
#print axioms gonality_constant_extension_of_smoothProper
#print axioms exists_finite_extension_gonality_le
#print axioms gonality_constant_extension
end
end Theorem12
