import GonalityFiniteProjectiveDVR
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Gonality specialization with specified fraction and residue fields
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalitySpecialization

noncomputable section

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

local notation "F" => (X ↘ Spec (CommRingCat.of R))

/-- The actual fibre of a scheme over `Spec R` along an algebra of field coefficients, with
its structure over that coefficient field. -/
abbrev algebraFieldFiberStructure (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (K : Type u) [Field K] [Algebra R K] :
    pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K) ⟶ Spec (.of K) :=
  pullback.snd _ _

instance (K : Type u) [Field K] [Algebra R K] :
    GeometricallyIntegral (algebraFieldFiberStructure (R := R) X K) := by
  unfold algebraFieldFiberStructure
  infer_instance

/-- Identifying an ideal's residue field with a specified coefficient field identifies
the gonalities of the corresponding fibres. -/
theorem fieldMorphismGonality_primeFiber_eq_of_algEquiv {p : PrimeSpectrum R}
    {K : Type u} [Field K] [Algebra R K] (a : p.asIdeal.ResidueField ≃ₐ[R] K) :
    fieldMorphismGonality (algebraFieldFiberStructure (R := R) X K) =
      fieldMorphismGonality (primeFiberStructure (X := X) p) := by
  let k := p.asIdeal.ResidueField
  let b := Spec.map (CommRingCat.ofHom a.toRingHom)
  have hb : b ≫ Spec.algebraMap R k = Spec.algebraMap R K := by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R k)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun q : R →+* K ↦ Spec.map (CommRingCat.ofHom q)) (a.toAlgHom.comp_algebraMap)
  let e := a.toRingEquiv.toCommRingCatIso
  have : IsIso b := show IsIso (Spec.map e.hom) from inferInstance
  let d := Spec.algebraMap R K
  let g := algebraFieldFiberStructure (R := R) X K
  let j : pullback F d ⟶ primeFiber X p :=
    pullback.lift (pullback.fst F d) (g ≫ b) (by
      rw [Category.assoc, hb, pullback.condition])
  have h : IsPullback j g (primeFiberStructure (X := X) p) b := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback F _)
    rw [hb]
    simpa only [j, pullback.lift_fst] using (IsPullback.of_hasPullback F d)
  have : IsProper (primeFiberStructure (X := X) p) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback F _) inferInstance
  have : SmoothOfRelativeDimension 1 (primeFiberStructure (X := X) p) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback F _) inferInstance
  exact fieldMorphismGonality_eq_of_isPullback_iso h

/-- Over a local ring, the ideal residue field of the closed point identifies with
the usual residue field as an algebra over the local ring. -/
def closedPrimeResidueAlgEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    (IsLocalRing.closedPoint R).asIdeal.ResidueField ≃ₐ[R] ResidueField R :=
  let _ : IsFractionRing (ResidueField R) (ResidueField R) :=
    IsLocalization.self fun _ hx ↦ isUnit_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hx)
  let _ : IsFractionRing (ResidueField R) (maximalIdeal R).ResidueField :=
    inferInstanceAs (IsFractionRing (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField)
  (IsLocalization.algEquiv (nonZeroDivisors (ResidueField R))
    (maximalIdeal R).ResidueField (ResidueField R)).restrictScalars R


/-- The specialization inequality over a DVR with a given fraction field and with the
ordinary residue field as closed coefficient field. -/
theorem gonality_le_of_finiteToProjectiveLine_dvr_concrete
    [IsDomain R] [IsDiscreteValuationRing R] [IsRegularRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (j : X ⟶ projectiveLine R) [IsFinite j] [j.IsOver (Spec (.of R))] :
    fieldMorphismGonality (algebraFieldFiberStructure (R := R) X (ResidueField R)) ≤
      fieldMorphismGonality (algebraFieldFiberStructure (R := R) X K) := by
  have hg := fieldMorphismGonality_primeFiber_eq_of_algEquiv (X := X)
    (p := (⊥ : PrimeSpectrum R))
    (IsLocalization.algEquiv (nonZeroDivisors R) ((⊥ : Ideal R).ResidueField) K)
  have hs := fieldMorphismGonality_primeFiber_eq_of_algEquiv (X := X)
    (closedPrimeResidueAlgEquiv R)
  rw [hg, hs]
  exact gonality_le_of_finiteToProjectiveLine_dvr j

#print axioms fieldMorphismGonality_primeFiber_eq_of_algEquiv
#print axioms closedPrimeResidueAlgEquiv
#print axioms gonality_le_of_finiteToProjectiveLine_dvr_concrete

end
end GonalitySpecialization
