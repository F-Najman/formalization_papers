import ModularCanonicalThreeDVR
import ModularCanonicalGenericIntegral
import FiniteProjectiveDVRClosedFiber
import DensityCanonicalModularDivisor
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.ResidueField
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Geometric integrality of the canonical characteristic-three modular fibre
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "B" => PrimeToLevelRing N
local notation "M" => modularNormalizationStructure N
local notation "A" => modularThreeDVR

omit [NeZero N] in
private theorem fieldSpecMap_comp_coefficients (R K : Type) [CommRing R] [Field K]
    [Algebra B R] (a : R →+* K) (hK : (N : K) ≠ 0) :
    Spec.map (CommRingCat.ofHom a) ≫ Spec.algebraMap B R = toLevelInvertBase N K hK := by
  unfold Spec.algebraMap toLevelInvertBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun b : B →+* K ↦ Spec.map (CommRingCat.ofHom b))
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  exact Subsingleton.elim _ _

private theorem baseChangedModularField_isPullback (R K : Type) [CommRing R] [Field K] [Algebra B R]
    (a : R →+* K) (hK : (N : K) ≠ 0) :
    let b := Spec.algebraMap B R
    let f := pullback.snd M b
    let c := Spec.map (CommRingCat.ofHom a)
    IsPullback (pullback.fst f c ≫ pullback.fst M b) (pullback.snd f c) M (toLevelInvertBase N K hK) := by
  dsimp only
  rw [← fieldSpecMap_comp_coefficients N R K a hK]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

omit [NeZero N] in
private theorem level_ne_zero_of_coefficientRing (R K : Type) [CommRing R] [Field K]
    [Algebra B R] (a : R →+* K) : (N : K) ≠ 0 := by
  have h : IsUnit (N : B) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B) (N : ℤ)
  exact (show IsUnit (N : K) from by
    simpa only [map_natCast] using (h.map (algebraMap B R)).map a).ne_zero

/-- The canonical fibre over a field that lifts to a mixed-characteristic DVR is connected. -/
theorem modularJLineFiber_connectedSpace_of_DVR_lift (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (R k : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field k] [Algebra B R] [Algebra R k]
    (hq : Function.Surjective (algebraMap R k)) (hk : (N : k) ≠ 0) :
    ConnectedSpace (modularJLineFiber N k hk) := by
  let b := Spec.algebraMap B R
  let X := pullback M b
  let f := pullback.snd M b
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  let j := baseChangedModularNormalizationToJLine N R
  have : IsFinite j := baseChangedModularNormalizationToJLine_isFinite N R hN
  have : j.IsOver (Spec (.of R)) := ⟨baseChangedModularNormalizationToJLine_comp N R⟩
  have : IsProper (X ↘ Spec (.of R)) := baseChangedModularNormalizationStructure_isProper N R hN
  have : Smooth f := MorphismProperty.of_isPullback (IsPullback.of_hasPullback M b)
    (modularNormalizationStructure_smooth_proper N hN hEven).1
  have : Flat (X ↘ Spec (.of R)) := by
    change Flat f
    infer_instance
  let K := FractionRing R
  let a := algebraMap R K
  let c := Spec.map (CommRingCat.ofHom a)
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let hK := level_ne_zero_of_coefficientRing N R K a
  let e := (baseChangedModularField_isPullback N R K a hK).isoPullback
  have he : e.hom ≫ modularJLineFiberStructure N K hK = pullback.snd f c :=
    (baseChangedModularField_isPullback N R K a hK).isoPullback_hom_snd
  have : GeometricallyIntegral (pullback.snd (X ↘ Spec (.of R)) c) := by
    change GeometricallyIntegral (pullback.snd f c)
    rw [← he, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
    exact modularJLineFiber_geometricallyIntegral_of_ratAlgebra N hN hEven K hK
  have hConn := finiteToProjectiveLine_principalClosedFiber_connectedSpace R K j hq
  let e' := (baseChangedModularField_isPullback N R k (algebraMap R k) hk).isoPullback
  exact e'.hom.homeomorph.connectedSpace_iff.mp hConn

/-- Localizing the integers at three preserves characteristic zero. -/
theorem modularThreeDVR_charZero : CharZero A := by
  have : modularThreePrime.asIdeal.IsPrime := modularThreePrime.isPrime
  exact charZero_of_injective_algebraMap
    (IsLocalization.injective A modularThreePrime.asIdeal.primeCompl_le_nonZeroDivisors)

private theorem geometricallyIntegral_of_connected_over_algClosed
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme} (f : X ⟶ baseField K)
    [Smooth f] [ConnectedSpace X] : GeometricallyIntegral f := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have hDense : Dense (closedPoints X) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨p, hp⟩ := hDense.nonempty
  exact Smooth.geometricallyIntegral_of_section (pointOfClosedPoint_comp f p hp)

/-- The canonical curve over `𝔽₃` is geometrically integral at even prime-to-three level. The
residue field of the strict henselization provides the algebraic closure in which connectedness
is checked. -/
theorem modularJLineFiber_f3_geometricallyIntegral (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (h3 : (N : ZMod 3) ≠ 0) :
    GeometricallyIntegral (modularJLineFiberStructure N (ZMod 3) h3) := by
  let Ω := AlgebraicClosure (ResidueField A)
  let e₃ : ZMod 3 →+* Ω := (algebraMap (ResidueField A) Ω).comp modularThreeResidueFieldIso.symm.toRingHom
  let : Finite (ResidueField A) := Finite.of_injective _ modularThreeResidueFieldIso.injective
  have : IsLocalHom (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A (ResidueField A) Ω]
    exact RingHom.isLocalHom_comp (algebraMap (ResidueField A) Ω) (residue A)
  let R := StrictHenselization.algebra A Ω
  let r := StrictHenselization.toTarget A Ω
  let : Algebra B R := ((algebraMap A R).comp (modularThreeBaseRingMap N h3)).toAlgebra
  let : Algebra R Ω := r.toRingHom.toAlgebra
  have : Module.FaithfullyFlat A R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : CharZero A := modularThreeDVR_charZero
  have : CharZero R := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A R)
  have hΩ : (N : Ω) ≠ 0 := by
    rw [← map_natCast e₃]
    exact (map_ne_zero e₃).mpr h3
  have : ConnectedSpace (modularJLineFiber N Ω hΩ) :=
    modularJLineFiber_connectedSpace_of_DVR_lift N hN hEven R Ω
      (StrictHenselization.toTarget_surjective A Ω) hΩ
  have : Smooth (modularJLineFiberStructure N Ω hΩ) := modularJLineFiber_smooth N hN hEven Ω hΩ
  have hI := geometricallyIntegral_of_connected_over_algClosed (modularJLineFiberStructure N Ω hΩ)
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (modularJLineFiberMapOfField_isPullback N e₃ h3 hΩ).flip
    (show Surjective (Spec.map (CommRingCat.ofHom e₃)) from inferInstance) hI

#print axioms modularThreeDVR_charZero
#print axioms modularJLineFiber_connectedSpace_of_DVR_lift
#print axioms modularJLineFiber_f3_geometricallyIntegral

end
end NajmanSupersingular.YOneModel
