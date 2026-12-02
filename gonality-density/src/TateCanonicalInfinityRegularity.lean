import TateCanonicalResidueRegularity
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# Descending regularity from the formal Tate chart at j-infinity
-/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (k : Type) [Field k] [Algebra (PrimeToLevelRing N) k]

local notation "A" => PrimeToLevelRing N
local notation "T" => tateCanonicalFormalModel N k
local notation "F" => modularNormalizationToJLine N
local notation "b" => projectiveLine.baseChangeProjection A k

private def formalReciprocalJ : k[X] →+* k⟦X⟧ :=
  (tateReciprocalJCoordinate k).substAlgEquiv.toRingHom.comp Polynomial.coeToPowerSeries.ringHom

private def formalJOverField : Spec (.of k⟦X⟧) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (formalReciprocalJ k)) ≫ projectiveLine.polynomialChartι k 1

omit [NeZero N] in
private theorem formalJOverField_comp :
    formalJOverField k ≫ b = tateFormalJMap N k := by
  unfold formalJOverField tateFormalJMap tateReciprocalJRingMap formalReciprocalJ
  rw [Category.assoc, projectiveLine.polynomialChartι_comp_baseChangeProjection,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]

private theorem formalReciprocalJ_flat : (formalReciprocalJ k).Flat := by
  let e := MvPolynomial.uniqueAlgEquiv k PUnit
  let P := MvPolynomial PUnit k
  let f : P →+* PowerSeries k := algebraMap P (MvPowerSeries PUnit k)
  have hf : f.Flat := by
    apply RingHom.flat_algebraMap_iff.mpr
    exact Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv PUnit k).toLinearEquiv
  have hpoly :
      (Polynomial.coeToPowerSeries.ringHom : k[X] →+* k⟦X⟧) = f.comp e.symm.toRingHom := by
    apply RingHom.ext
    intro x
    exact Polynomial.pUnitAlgEquiv_symm_toPowerSeries (f := x)
  unfold formalReciprocalJ
  rw [hpoly]
  exact ((RingHom.Flat.of_bijective e.symm.bijective).comp hf).comp
    (RingHom.Flat.of_bijective (tateReciprocalJCoordinate k).substAlgEquiv.bijective)

private theorem formalJOverField_flat : Flat (formalJOverField k) := by
  let fJ := CommRingCat.ofHom (formalReciprocalJ k)
  have : Flat (Spec.map fJ) := Flat.SpecMap_iff.mpr (formalReciprocalJ_flat k)
  exact Flat.comp (Spec.map fJ) (projectiveLine.polynomialChartι k 1)

/-- The point (j^{-1}=0) in the infinity chart of the projective j-line over a field. -/
def tateJLineInfinity : Spec (.of k) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫ projectiveLine.polynomialChartι k 1

private def tateDiskZero : Spec (.of k) ⟶ Spec (.of k⟦X⟧) :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

private theorem tateDiskZero_comp :
    tateDiskZero k ≫ formalJOverField k = tateJLineInfinity k := by
  have h : (PowerSeries.constantCoeff : k⟦X⟧ →+* k).comp (formalReciprocalJ k) =
      Polynomial.evalRingHom 0 := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change PowerSeries.constantCoeff (formalReciprocalJ k (Polynomial.C c)) = _
      have hc : formalReciprocalJ k (Polynomial.C c) = PowerSeries.C c := by
        simp only [formalReciprocalJ, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_C]
        change (tateReciprocalJCoordinate k).substAlgEquiv (PowerSeries.C c) = _
        rw [PowerSeries.C_eq_algebraMap, AlgEquiv.commutes]
      rw [hc, PowerSeries.constantCoeff_C]
      simp
    · change PowerSeries.constantCoeff (formalReciprocalJ k Polynomial.X) = _
      have hx : formalReciprocalJ k Polynomial.X = (tateReciprocalJCoordinate k).toPowerSeries := by
        simp only [formalReciprocalJ, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_X]
        change (tateReciprocalJCoordinate k).substAlgEquiv PowerSeries.X = _
        exact tateReciprocalJCoordinate_subst_X k
      rw [hx, (tateReciprocalJCoordinate k).constantCoeff_toPowerSeries]
      simp
  unfold tateDiskZero formalJOverField tateJLineInfinity
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h]

/-- The actual canonical j-line model after changing its arithmetic base to the field. -/
abbrev canonicalJLineModelOverField := pullback F b

/-- The canonical model's map to the j-line over the field. -/
abbrev canonicalJLineMapOverField :
    canonicalJLineModelOverField N k ⟶ projectiveLine k :=
  pullback.snd F b

private def fromFormalTateToCanonicalField {L : Type} [Field L] [Algebra A L]
    (g : Spec (.of L⟦X⟧) ⟶ projectiveLine k) (hg : g ≫ b = tateFormalJMap N L) :
    tateCanonicalFormalModel N L ⟶ canonicalJLineModelOverField N k :=
  pullback.lift (pullback.fst _ _) (tateCanonicalFormalStructure N L ≫ g) (by
    rw [Category.assoc, hg, pullback.condition])

private theorem fromFormalTateToCanonicalField_isPullback {L : Type} [Field L] [Algebra A L]
    (g : Spec (.of L⟦X⟧) ⟶ projectiveLine k) (hg : g ≫ b = tateFormalJMap N L) :
    IsPullback (fromFormalTateToCanonicalField N k g hg) (tateCanonicalFormalStructure N L)
      (canonicalJLineMapOverField N k) g := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback F b)
  rw [hg]
  simpa only [fromFormalTateToCanonicalField, pullback.lift_fst] using
    (IsPullback.of_hasPullback F (tateFormalJMap N L))

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalJLine_regular_stalk_of_formalLift {L : Type} [Field L] [Algebra A L]
    (hN : 4 ≤ N) (hReg : IsRegularRing (TateCanonicalFormalRing N L))
    (g : Spec (.of L⟦X⟧) ⟶ projectiveLine k) (hg : g ≫ b = tateFormalJMap N L)
    (hFlat : Flat g) (y : canonicalJLineModelOverField N k)
    (hy : (canonicalJLineMapOverField N k) y ∈ Set.range g) :
    IsRegularLocalRing ((canonicalJLineModelOverField N k).presheaf.stalk y) := by
  let T' := tateCanonicalFormalModel N L
  let a := fromFormalTateToCanonicalField N k g hg
  have pb := fromFormalTateToCanonicalField_isPullback N k g hg
  have : Flat a := MorphismProperty.of_isPullback pb.flip hFlat
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback pb y z hz.symm
  have : IsFinite (tateCanonicalFormalStructure N L) := tateCanonicalFormalStructure_finite N L hN
  have : IsAffine T' := isAffine_of_isAffineHom (tateCanonicalFormalStructure N L)
  have : IsRegularLocalRing ((Spec (.of (TateCanonicalFormalRing N L))).presheaf.stalk (T'.isoSpec.hom w)) :=
    isRegularLocalRing_stalk_Spec _ _
  have : IsRegularLocalRing (T'.presheaf.stalk w) :=
    (isRegularLocalRing_stalk_iff_of_isOpenImmersion T'.isoSpec.hom w).mp inferInstance
  exact hw ▸ a.isRegularLocalRing_stalk_of_flat w

/-- Every point of the field model above j-infinity has a regular local ring if its actual
formal Tate algebra is regular. The comparison uses the flat formal disk and contains
every point over j-infinity. -/
theorem canonicalJLine_regular_stalk_of_infinity (hN : 4 ≤ N)
    (hReg : IsRegularRing (TateCanonicalFormalRing N k))
    (y : canonicalJLineModelOverField N k)
    (hy : (canonicalJLineMapOverField N k) y ∈ Set.range (tateJLineInfinity k)) :
    IsRegularLocalRing ((canonicalJLineModelOverField N k).presheaf.stalk y) := by
  refine canonicalJLine_regular_stalk_of_formalLift N k hN hReg (formalJOverField k)
    (formalJOverField_comp N k) (formalJOverField_flat k) y ?_
  obtain ⟨z, rfl_eq⟩ := hy
  refine ⟨tateDiskZero k z, ?_⟩
  rw [← Scheme.Hom.comp_apply, tateDiskZero_comp, rfl_eq]

variable (L : Type) [Field L] [Algebra (PrimeToLevelRing N) L] [Algebra k L]
  [IsScalarTower (PrimeToLevelRing N) k L]

private def formalJOverFieldExtension : Spec (.of L⟦X⟧) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (formalReciprocalJ L)) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k L))) ≫
      projectiveLine.polynomialChartι k 1

omit [NeZero N] in
private theorem formalJOverFieldExtension_comp :
    formalJOverFieldExtension k L ≫ b = tateFormalJMap N L := by
  unfold formalJOverFieldExtension tateFormalJMap tateReciprocalJRingMap formalReciprocalJ
  rw [Category.assoc, Category.assoc, projectiveLine.polynomialChartι_comp_baseChangeProjection,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 1
  congr 1
  rw [RingHom.comp_assoc, Polynomial.mapRingHom_comp, ← IsScalarTower.algebraMap_eq A k L]

private theorem formalJOverFieldExtension_flat : Flat (formalJOverFieldExtension k L) := by
  let specCoe := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k L)))
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hFlat : Flat specCoe :=
    MorphismProperty.of_isPullback (isPullback_SpecMap_polynomial k L).flip inferInstance
  have hJ : Flat (Spec.map (CommRingCat.ofHom (formalReciprocalJ L))) :=
    Flat.SpecMap_iff.mpr (formalReciprocalJ_flat L)
  exact Flat.comp _ _

private theorem tateJLineInfinity_comp_extension :
    tateJLineInfinity L ≫ projectiveLine.baseChangeProjection k L =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ tateJLineInfinity k := by
  unfold tateJLineInfinity
  rw [Category.assoc, projectiveLine.polynomialChartι_comp_baseChangeProjection,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    simp [Polynomial.evalRingHom]
  · simp [Polynomial.evalRingHom]

/-- The actual formal chart over any field extension also detects regularity at the
j-infinity points of the field model below it. -/
theorem canonicalJLine_regular_stalk_of_infinity_after_fieldExtension
    (hN : 4 ≤ N) (hReg : IsRegularRing (TateCanonicalFormalRing N L))
    (y : canonicalJLineModelOverField N k)
    (hy : (canonicalJLineMapOverField N k) y ∈ Set.range (tateJLineInfinity k)) :
    IsRegularLocalRing ((canonicalJLineModelOverField N k).presheaf.stalk y) := by
  refine canonicalJLine_regular_stalk_of_formalLift N k hN hReg (formalJOverFieldExtension k L)
    (formalJOverFieldExtension_comp N k L) (formalJOverFieldExtension_flat k L) y ?_
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w⟩ : Nonempty (Spec (.of L)) := inferInstance
  refine ⟨tateDiskZero L w, ?_⟩
  have hcomp : formalJOverField L ≫ projectiveLine.baseChangeProjection k L =
      formalJOverFieldExtension k L := by
    unfold formalJOverField formalJOverFieldExtension
    rw [Category.assoc, projectiveLine.polynomialChartι_comp_baseChangeProjection]
  rw [← hcomp, ← Scheme.Hom.comp_apply, ← Category.assoc, tateDiskZero_comp,
    tateJLineInfinity_comp_extension, Scheme.Hom.comp_apply]
  exact (congrArg (tateJLineInfinity k) (Subsingleton.elim _ z)).trans hz

#print axioms canonicalJLine_regular_stalk_of_infinity
#print axioms canonicalJLine_regular_stalk_of_infinity_after_fieldExtension

end
end NajmanSupersingular.YOneModel
