import Theorem13bCuspAbsoluteEtale
import TatePuncturedJFlat

/-! The puncture and the formal infinity-chart map of the arithmetic Tate disk. -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open NajmanSupersingular.YOneModel
open scoped PowerSeries

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem coeToPowerSeries_flat (R : Type) [CommRing R] [IsNoetherianRing R] :
    (Polynomial.coeToPowerSeries.ringHom : R[X] →+* R⟦X⟧).Flat := by
  let e := MvPolynomial.uniqueAlgEquiv R PUnit
  let S := MvPolynomial PUnit R
  let k : S →+* PowerSeries R := algebraMap S (MvPowerSeries PUnit R)
  have hf : k.Flat := by
    apply RingHom.flat_algebraMap_iff.mpr
    exact Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv PUnit R).toLinearEquiv
  have h :
      (Polynomial.coeToPowerSeries.ringHom : R[X] →+* R⟦X⟧) = k.comp e.symm.toRingHom := by
    apply RingHom.ext
    intro p
    exact Polynomial.pUnitAlgEquiv_symm_toPowerSeries (f := p)
  rw [h]
  exact (RingHom.Flat.of_bijective e.symm.bijective).comp hf

private theorem polynomialCoefficientMap_flat (B R : Type) [CommRing B] [CommRing R]
    [Algebra B R] [Module.Flat B R] : (Polynomial.mapRingHom (algebraMap B R)).Flat := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap B R))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact (Flat.SpecMap_iff (f := CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap B R)))).mp
    (MorphismProperty.of_isPullback (isPullback_SpecMap_polynomial B R).flip inferInstance)

/-- The reciprocal-j coordinate gives a flat formal chart over any flat Noetherian
coefficient extension. -/
theorem tateReciprocalPolynomial_flat (A C : Type) [CommRing A] [CommRing C]
    [Algebra A C] [IsNoetherianRing C] [Module.Flat A C] :
    RingHom.Flat (((tateReciprocalJCoordinate C).substAlgEquiv.toRingHom.comp
      Polynomial.coeToPowerSeries.ringHom).comp
      (Polynomial.mapRingHom (algebraMap A C))) :=
  (polynomialCoefficientMap_flat A C).comp ((coeToPowerSeries_flat C).comp
    (RingHom.Flat.of_bijective (f := (tateReciprocalJCoordinate C).substAlgEquiv.toRingHom)
      ((tateReciprocalJCoordinate C).substAlgEquiv.bijective)))

variable (p : ℕ) [Fact p.Prime]
variable (C : Type) [CommRing C] [Algebra (DVR p) C]

local notation "R" => DVR p
local notation "A" => C⟦X⟧
local notation "D" => PuncturedTateDisk C
local notation "r" => Spec.map (CommRingCat.ofHom (algebraMap A D))

/-- The arithmetic inverse-j coordinate of the Tate series over `ℤ_(p)`. -/
def arithmeticTateReciprocalJ : R[X] →+* A :=
  ((tateReciprocalJCoordinate C).substAlgEquiv.toRingHom.comp
    Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (algebraMap R C))

/-- The formal Tate j-map over the arithmetic projective line. -/
def arithmeticTateFormalJ : Spec (.of A) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (arithmeticTateReciprocalJ p C)) ≫ projectiveLine.polynomialChartι R 1

/-- The arithmetic formal Tate map is flat over flat Noetherian coefficients. -/
theorem arithmeticTateFormalJ_flat [IsNoetherianRing C] [Module.Flat R C] :
    Flat (arithmeticTateFormalJ p C) := by
  have hf : RingHom.Flat (arithmeticTateReciprocalJ p C) :=
    tateReciprocalPolynomial_flat R C
  have : Flat (Spec.map (CommRingCat.ofHom (arithmeticTateReciprocalJ p C))) :=
    Flat.SpecMap_iff.mpr hf
  exact Flat.comp _ _

variable (N : ℕ) [NeZero N] (hg : ¬ p ∣ N) [Algebra (PrimeToLevelRing N) C]
local notation "B" => PrimeToLevelRing N

/-- On the puncture the actual affine Tate j-value agrees with the reciprocal formal map. -/
theorem arithmeticTateAffineJ_comp_chart
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg)) :
    arithmeticTateAffineJ p C ≫ projectiveLine.polynomialChartι R 0 =
      r ≫ arithmeticTateFormalJ p C := by
  let : Algebra B R := (coefficientMap p N hg).toAlgebra
  let z := projectiveLine.baseChangeProjection B R
  have hz : arithmeticTateFormalJ p C ≫ z = tateFormalJMap N C := by
    unfold arithmeticTateFormalJ tateFormalJMap arithmeticTateReciprocalJ tateReciprocalJRingMap
    rw [Category.assoc, projectiveLine.polynomialChartι_comp_baseChangeProjection,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, RingHom.comp_assoc,
      Polynomial.mapRingHom_comp, ht]
    rfl
  apply (projectiveLine.isPullback_baseChangeProjection B R).hom_ext
  · rw [Category.assoc, projectiveLine.polynomialChartι_comp_baseChangeProjection]
    have h₀ := arithmeticTateAffineJ_projective N p hg C ht
    change arithmeticTateAffineJ p C ≫
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap B R))) ≫
        projectiveLine.polynomialChartι B 0 = _ at h₀
    rw [h₀, Category.assoc, show arithmeticTateFormalJ p C ≫
      projectiveLine.baseChangeProjection B R = tateFormalJMap N C from hz]
    exact puncturedTateFamily_jMap_eq_formal N C
  · unfold arithmeticTateFormalJ arithmeticTateAffineJ
    simp only [Category.assoc, projectiveLine.polynomialChartι_over]
    let c : R →+* D :=
      ((algebraMap A D).comp PowerSeries.C).comp (algebraMap R C)
    let e := Polynomial.eval₂RingHom c (puncturedTateCurve C).j
    have hc : e.comp (algebraMap R R[X]) =
        (algebraMap A D).comp ((arithmeticTateReciprocalJ p C).comp (algebraMap R R[X])) := by
      apply RingHom.ext
      intro x
      change e (Polynomial.C x) = algebraMap A D (arithmeticTateReciprocalJ p C (Polynomial.C x))
      simp only [e, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, c, RingHom.comp_apply,
        arithmeticTateReciprocalJ, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        PowerSeries.C_eq_algebraMap]
      exact congrArg (algebraMap A D)
        ((tateReciprocalJCoordinate C).substAlgEquiv.commutes ((algebraMap R C) x)).symm
    have hw := congrArg (fun f : R →+* D ↦ Spec.map (CommRingCat.ofHom f)) hc
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using hw

/-- The affine punctured Tate j-value is a flat map. -/
theorem arithmeticTateAffineJ_flat [IsNoetherianRing C] [Module.Flat R C]
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg)) :
    Flat (arithmeticTateAffineJ p C) := by
  let j := arithmeticTateAffineJ p C
  let i := projectiveLine.polynomialChartι R 0
  have h : IsPullback (𝟙 (Spec (.of D))) j (j ≫ i) i :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have : Flat (j ≫ i) := by
    rw [arithmeticTateAffineJ_comp_chart p C N hg ht]
    have : Flat (arithmeticTateFormalJ p C) := arithmeticTateFormalJ_flat p C
    have : Flat r := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    infer_instance
  exact MorphismProperty.of_isPullback h inferInstance

#print axioms arithmeticTateFormalJ_flat
#print axioms arithmeticTateAffineJ_flat
#print axioms arithmeticTateAffineJ_comp_chart

end
end Theorem13
