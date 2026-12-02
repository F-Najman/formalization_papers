import IgusaChartActionTensor
import IgusaChartActionDifferent
import IgusaChartDifferentDescent
import IgusaDiscDescent

/-! # The descended different of the primitive forgetful map -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaPrimitiveDivisor
open scoped PowerSeries TensorProduct

namespace IgusaChartAction

noncomputable section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

universe u

private theorem commutes_of_tensorEquiv
    {A B C T : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    [Algebra A B] [Algebra A C] [Algebra B T] [Algebra C T]
    (e : B ⊗[A] C ≃+* T)
    (hB : ∀ b : B, e (b ⊗ₜ[A] (1 : C)) = algebraMap B T b)
    (hC : ∀ c : C, e ((1 : B) ⊗ₜ[A] c) = algebraMap C T c) (a : A) :
    algebraMap B T (algebraMap A B a) = algebraMap C T (algebraMap A C a) := by
  rw [← hB, ← hC]
  apply congrArg e
  simpa only [Algebra.smul_def, mul_one] using
    ((TensorProduct.smul_tmul' (R := A) a (1 : B) (1 : C)).symm.trans
      (TensorProduct.smul_tmul (R := A) a (1 : B) (1 : C)))

private theorem residue_separable_of_algClosed_base
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [IsLocalHom (algebraMap B C)]
    [IsAlgClosed (ResidueField A)] [Module.Finite A C] :
    Algebra.IsSeparable (ResidueField B) (ResidueField C) := by
  have hs : Function.Surjective (algebraMap (ResidueField A) (ResidueField C)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.surjective
  constructor
  intro z
  obtain ⟨a, rfl⟩ := hs z
  rw [IsScalarTower.algebraMap_apply (ResidueField A) (ResidueField B) (ResidueField C)]
  exact isSeparable_algebraMap _

section Actual

variable {A D : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing D] [Algebra A D] [IsDomain D] [IsDiscreteValuationRing D]
  [IsAdicComplete (maximalIdeal D) D] [Module.FaithfullyFlat A D]
  {E : EllipticCurveGeom (Spec (.of A))} {E' : EllipticCurveGeom (Spec (.of D))}
  (P : FamilyPullback E' E (Spec.map (CommRingCat.ofHom (algebraMap A D))))
  {W : WeierstrassCurve D} [W.IsElliptic]
  (p : ℕ) [Fact p.Prime] [CharP D p] [CharP (ResidueField D) p]
  (hA : (p : Γ(Spec (.of A), ⊤)) = 0) (Q : PointedModel E' W)
  (hs : (W.map (residue D)).IsSupersingular p)
  (hh : Irreducible (PowerSeries.coeff (p - 1) W.formalGroup.invariantDifferential))

private abbrev R (n : ℕ) := residualSections (E := E) p hA n
private abbrev Cr (n : ℕ) := ChartRing (primitive (verschiebungSeries W.formalGroup p) n)

include P Q hs hh in
/-- An uncompleted primitive ring is a DVR when a faithfully flat test chart has a simple
Hasse zero. -/
theorem residualSections_isDvr (n : ℕ) :
    ∃ (_ : IsDomain (R (E := E) p hA n)), IsDiscreteValuationRing (R (E := E) p hA n) := by
  let B := R (E := E) p hA n
  let f := structureMap E p hA n
  let _ : Algebra A B := residualSectionsAlgebra (E := E) p hA n
  obtain ⟨hf, hflat⟩ := finite_flat E p hA n
  let _ : Module.Finite A B := affineAlgebra_finite f
  let _ : Module.Flat A B := affineAlgebra_flat f
  let H := primitive_chart_of_supersingular W p hs hh n
  let _ : IsDomain (Cr (W := W) p n) := H.domain
  let _ : IsDiscreteValuationRing (Cr (W := W) p n) := H.dvr
  obtain ⟨e, _, _⟩ := exists_chartProjection_tensorEquiv P p hA Q hs hh n
  let _ : IsDomain (B ⊗[A] D) := e.toMulEquiv.isDomain_iff.mpr inferInstance
  exact IgusaDiscDescent.dvr_of_test B
    (_root_.IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm)

omit [IsDomain A] [IsDiscreteValuationRing A] in
private theorem residualSections_scalarTower (n : ℕ) :
    let _ : Algebra A (R (E := E) p hA n) := residualSectionsAlgebra (E := E) p hA n
    let _ : Algebra A (R (E := E) p hA (n + 1)) := residualSectionsAlgebra (E := E) p hA (n + 1)
    let _ : Algebra (R (E := E) p hA n) (R (E := E) p hA (n + 1)) :=
      residualTransitionAlgebra (E := E) p hA n
    IsScalarTower A (R (E := E) p hA n) (R (E := E) p hA (n + 1)) := by
  dsimp only
  let B := R (E := E) p hA n
  let C := R (E := E) p hA (n + 1)
  let _ : Algebra A B := residualSectionsAlgebra (E := E) p hA n
  let _ : Algebra A C := residualSectionsAlgebra (E := E) p hA (n + 1)
  let _ : Algebra B C := residualTransitionAlgebra (E := E) p hA n
  apply IsScalarTower.of_algebraMap_eq
  intro x
  have h : primitiveForget E p hA n ≫ structureMap E p hA n = structureMap E p hA (n + 1) :=
    Over.w (residualForget E p hA n)
  have he := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop] at he
  change (structureMap E p hA (n + 1)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) = _
  rw [← he]
  rfl


include P Q hs hh in
set_option maxHeartbeats 1500000 in
/-- The different of the actual primitive forgetful map on uncompleted coordinate rings
is the predicted power of the upper maximal ideal. The auxiliary extension may be any
faithfully flat complete test DVR preserving the base uniformizer and residue field. -/
theorem dvrDifferent_primitiveForget [IsAlgClosed (ResidueField A)]
    (hmax : (maximalIdeal A).map (algebraMap A D) = maximalIdeal D)
    (hres : ∀ d : D, ∃ a : A, d - algebraMap A D a ∈ maximalIdeal D) (n : ℕ) :
    let B := residualSections (E := E) p hA n
    let C := residualSections (E := E) p hA (n + 1)
    let _ : Algebra B C := residualTransitionAlgebra (E := E) p hA n
    DvrDifferent B C ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) := by
  dsimp only
  let B := R (E := E) p hA n
  let C := R (E := E) p hA (n + 1)
  let B' := Cr (W := W) p n
  let C' := Cr (W := W) p (n + 1)
  let V := verschiebungSeries W.formalGroup p
  let hV := constantCoeff_verschiebungSeries W.formalGroup p
  let _ : Algebra A B := residualSectionsAlgebra (E := E) p hA n
  let _ : Algebra A C := residualSectionsAlgebra (E := E) p hA (n + 1)
  let _ : Algebra B C := residualTransitionAlgebra (E := E) p hA n
  let _ : Algebra B' C' := (transition V hV n).toRingHom.toAlgebra
  let _ : Algebra B B' := (chartProjectionRingHom P p hA Q hs hh n).toAlgebra
  let _ : Algebra C C' := (chartProjectionRingHom P p hA Q hs hh (n + 1)).toAlgebra
  obtain ⟨hB, hBv⟩ := residualSections_isDvr P p hA Q hs hh n
  obtain ⟨hC, hCv⟩ := residualSections_isDvr P p hA Q hs hh (n + 1)
  let _ : IsDomain B := hB
  let _ : IsDomain C := hC
  let _ : IsDiscreteValuationRing B := hBv
  let _ : IsDiscreteValuationRing C := hCv
  let _ : IsScalarTower A B C := residualSections_scalarTower p hA n
  obtain ⟨hFinB, hFlatB⟩ := finite_flat E p hA n
  obtain ⟨hFinC, hFlatC⟩ := finite_flat E p hA (n + 1)
  let _ : Module.Finite A B := affineAlgebra_finite (structureMap E p hA n)
  let _ : Module.Finite A C := affineAlgebra_finite (structureMap E p hA (n + 1))
  let _ : Module.Flat A B := affineAlgebra_flat (structureMap E p hA n)
  let _ : Module.Flat A C := affineAlgebra_flat (structureMap E p hA (n + 1))
  let _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let _ : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  let _ : Module.Finite B C := Module.Finite.of_restrictScalars_finite A B C
  let _ : Algebra.IsIntegral B C := Algebra.IsIntegral.of_finite B C
  let _ : FaithfulSMul A B := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  let _ : FaithfulSMul A C := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  let _ : FaithfulSMul B C := Algebra.IsAlgebraic.faithfulSMul_tower_top A B C
  let _ : IsLocalHom (algebraMap A B) := Algebra.IsIntegral.isLocalHom _ _
  let _ : IsLocalHom (algebraMap A C) := Algebra.IsIntegral.isLocalHom _ _
  let _ : IsLocalHom (algebraMap B C) := Algebra.IsIntegral.isLocalHom _ _
  let _ : Algebra.IsSeparable (ResidueField B) (ResidueField C) :=
    residue_separable_of_algClosed_base (A := A)
  have hHeight : (W.formalGroup.map (residue D)).height p = 2 := by
    rw [← W.map_formalGroup (residue D)]
    exact ((W.map (residue D)).isSupersingular_iff_height_formalGroup_eq_two).mp hs
  have hTang : Irreducible (PowerSeries.coeff 1 (V 0)) := by
    dsimp only [V]
    rwa [coeff_one_verschiebungSeries_zero,
      W.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential (Fact.out : p.Prime)]
  have HC : DvrDifferent B' C' ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) :=
    dvrDifferent_transition W.formalGroup p hHeight hTang n
  let _ : IsDomain B' := HC.lowerDomain
  let _ : IsDomain C' := HC.upperDomain
  let _ : IsDiscreteValuationRing B' := HC.lowerDvr
  let _ : IsDiscreteValuationRing C' := HC.upperDvr
  let _ : FaithfulSMul B' C' := HC.faithful
  let _ : Algebra.IsSeparable (FractionRing B') (FractionRing C') := HC.separable
  let _ : Module.FaithfullyFlat C C' := chartProjection_faithfullyFlat P p hA Q hs hh (n + 1)
  obtain ⟨e, heC, heB⟩ := exists_chartTransition_tensorEquiv P p hA Q hs hh n
  let _ : Algebra B C' := ((algebraMap C C').comp (algebraMap B C)).toAlgebra
  let _ : IsScalarTower B C C' := IsScalarTower.of_algebraMap_eq (R := B) (S := C) (A := C') fun _ ↦ rfl
  let _ : IsScalarTower B B' C' := IsScalarTower.of_algebraMap_eq (R := B) (S := B') (A := C')
    (commutes_of_tensorEquiv (A := B) (B := C) (C := B') (T := C') e heC heB)
  let _ : Algebra.IsPushout B B' C C' := IgusaDifferentDescent.isPushout_of_ringEquiv_tensor e heC heB
  obtain ⟨e₀, he₀C, he₀D⟩ := exists_chartProjection_tensorEquiv P p hA Q hs hh (n + 1)
  let _ : IsScalarTower A D C' := inferInstance
  let _ : IsScalarTower A C C' := IsScalarTower.of_algebraMap_eq (R := A) (S := C) (A := C')
    fun x ↦ (IsScalarTower.algebraMap_apply A D C' x).trans
      (commutes_of_tensorEquiv (A := A) (B := C) (C := D) (T := C') e₀ he₀C he₀D x).symm
  let _ : Algebra.IsPushout A D C C' :=
    IgusaDifferentDescent.isPushout_of_ringEquiv_tensor e₀ he₀C he₀D
  have hmaxC : (maximalIdeal C).map (algebraMap C C') = maximalIdeal C' :=
    IgusaDifferentDescent.map_maximalIdeal_eq_of_having_same_residue hmax hres
  let _ : Algebra.IsSeparable (FractionRing B) (FractionRing C) :=
    IgusaDifferentDescent.isSeparable_fractionRing_of_isPushout_of_separable_residue
      (B' := B') (C' := C')
  exact ⟨IgusaDifferentDescent.differentIdeal_eq_maximalIdeal_pow_of_separable_residue hmaxC HC.ideal_eq⟩

end Actual

end
end IgusaChartAction
