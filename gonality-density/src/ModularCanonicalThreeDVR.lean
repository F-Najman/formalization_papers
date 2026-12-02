import ModularCanonicalRelativeCurve
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# The canonical smooth proper modular model over the localization at three
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing IsDedekindDomain
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

/-- The nonzero prime of `ℤ` defined by its reduction to `ℤ/3ℤ`. -/
def modularThreePrime : HeightOneSpectrum ℤ where
  asIdeal := RingHom.ker (Int.castRingHom (ZMod 3))
  isPrime := RingHom.ker_isPrime _
  ne_bot := by
    intro h
    have hm : (3 : ℤ) ∈ RingHom.ker (Int.castRingHom (ZMod 3)) := by
      apply RingHom.mem_ker.mpr
      decide
    rw [h, Ideal.mem_bot] at hm
    norm_num at hm

/-- The discrete valuation ring `ℤ_(3)`, with fraction field `ℚ`. -/
abbrev modularThreeDVR := Localization.AtPrime modularThreePrime.asIdeal

instance : IsDiscreteValuationRing modularThreeDVR :=
  modularThreePrime.isDiscreteValuationRing_localizationAtPrime

/-- Reduction of the localization of the integers at three. -/
def modularThreeResidueMap : modularThreeDVR →+* ZMod 3 :=
  IsLocalization.lift (M := modularThreePrime.asIdeal.primeCompl) (g := Int.castRingHom (ZMod 3))
    fun s ↦ isUnit_iff_ne_zero.mpr (fun hz ↦ s.property (RingHom.mem_ker.mpr hz))

theorem modularThreeResidueMap_surjective : Function.Surjective modularThreeResidueMap := by
  intro x
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective x
  refine ⟨algebraMap ℤ modularThreeDVR r, ?_⟩
  rw [modularThreeResidueMap, IsLocalization.lift_eq]
  exact hr

theorem modularThreeResidueMap_ker :
    RingHom.ker modularThreeResidueMap = maximalIdeal modularThreeDVR :=
  IsLocalRing.ker_eq_maximalIdeal modularThreeResidueMap modularThreeResidueMap_surjective

/-- The residue field of `ℤ_(3)` is identified with the field of three elements. -/
def modularThreeResidueFieldIso : ResidueField modularThreeDVR ≃+* ZMod 3 :=
  (Ideal.quotEquivOfEq modularThreeResidueMap_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective modularThreeResidueMap_surjective)

@[simp]
theorem modularThreeResidueFieldIso_comp :
    modularThreeResidueFieldIso.toRingHom.comp (residue modularThreeDVR) = modularThreeResidueMap := by
  ext x
  rfl

variable (N : ℕ) [NeZero N]

/-- The level localization maps to `ℤ_(3)` when three does not divide the level. -/
def modularThreeBaseRingMap (h3 : (N : ZMod 3) ≠ 0) : PrimeToLevelRing N →+* modularThreeDVR :=
  IsLocalization.Away.lift (N : ℤ) (g := algebraMap ℤ modularThreeDVR) <|
    (IsLocalization.AtPrime.isUnit_to_map_iff modularThreeDVR modularThreePrime.asIdeal _).mpr
      (fun h ↦ h3 (by simpa using RingHom.mem_ker.mp h))

abbrev modularThreeBaseMap (h3 : (N : ZMod 3) ≠ 0) : Spec (.of modularThreeDVR) ⟶ levelInvertBase N :=
  Spec.map (CommRingCat.ofHom (modularThreeBaseRingMap N h3))

/-- The actual canonical modular model localized at the prime three. -/
abbrev modularCanonicalThreeModel (h3 : (N : ZMod 3) ≠ 0) :=
  pullback (modularThreeBaseMap N h3) (modularNormalizationStructure N)

abbrev modularCanonicalThreeStructure (h3 : (N : ZMod 3) ≠ 0) :
    modularCanonicalThreeModel N h3 ⟶ Spec (.of modularThreeDVR) := pullback.fst _ _

/-- The arithmetic canonical model at three is smooth proper of relative dimension one. -/
theorem modularCanonicalThreeStructure_smooth_proper (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (h3 : (N : ZMod 3) ≠ 0) :
    SmoothOfRelativeDimension 1 (modularCanonicalThreeStructure N h3) ∧
      IsProper (modularCanonicalThreeStructure N h3) := by
  have h := modularNormalizationStructure_smoothOfRelativeDimension N hN hEven
  have := (modularNormalizationStructure_smooth_proper N hN hEven).2
  exact ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip h, inferInstance⟩

omit [NeZero N] in
private theorem modularThreeBaseMap_comp {K : Type} [Field K] (a : modularThreeDVR →+* K)
    (h3 : (N : ZMod 3) ≠ 0) (hK : (N : K) ≠ 0) :
    Spec.map (CommRingCat.ofHom a) ≫ modularThreeBaseMap N h3 = toLevelInvertBase N K hK := by
  unfold modularThreeBaseMap toLevelInvertBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun b : PrimeToLevelRing N →+* K ↦ Spec.map (CommRingCat.ofHom b))
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  exact Subsingleton.elim _ _

/-- For any field over the three-local base, its actual fibre in this model is the already
computed canonical j-line field model. -/
def modularCanonicalThreeFiber_iso (h3 : (N : ZMod 3) ≠ 0) {K : Type} [Field K]
    (a : modularThreeDVR →+* K) (hK : (N : K) ≠ 0) :
    pullback (Spec.map (CommRingCat.ofHom a)) (modularCanonicalThreeStructure N h3) ≅
      modularJLineFiber N K hK :=
  pullbackRightPullbackFstIso (modularThreeBaseMap N h3) (modularNormalizationStructure N)
      (Spec.map (CommRingCat.ofHom a)) ≪≫
    pullback.congrHom (modularThreeBaseMap_comp N a h3 hK) rfl ≪≫
      pullbackSymmetry _ _

@[reassoc (attr := simp)]
theorem modularCanonicalThreeFiber_iso_comp (h3 : (N : ZMod 3) ≠ 0) {K : Type} [Field K]
    (a : modularThreeDVR →+* K) (hK : (N : K) ≠ 0) :
    (modularCanonicalThreeFiber_iso N h3 a hK).hom ≫ modularJLineFiberStructure N K hK =
      pullback.fst _ (modularCanonicalThreeStructure N h3) := by
  unfold modularCanonicalThreeFiber_iso
  simp [pullback.congrHom]

/-- The actual open immersion into the three-local model's fibre, compatible with its field
structure map. -/
def modularCanonicalThreeFiberOpen (h3 : (N : ZMod 3) ≠ 0) {K : Type} [Field K]
    (a : modularThreeDVR →+* K) (hK : (N : K) ≠ 0) :
    geometricCurve N K ⟶ pullback (Spec.map (CommRingCat.ofHom a)) (modularCanonicalThreeStructure N h3) :=
  openToModularJLineFiber N K hK ≫ (modularCanonicalThreeFiber_iso N h3 a hK).inv

theorem modularCanonicalThreeFiberOpen_isOpenImmersion (hN : 4 ≤ N) (h3 : (N : ZMod 3) ≠ 0)
    {K : Type} [Field K] (a : modularThreeDVR →+* K) (hK : (N : K) ≠ 0) :
    IsOpenImmersion (modularCanonicalThreeFiberOpen N h3 a hK) := by
  have := openToModularJLineFiber_isOpenImmersion N hN K hK
  unfold modularCanonicalThreeFiberOpen
  infer_instance

@[reassoc (attr := simp)]
theorem modularCanonicalThreeFiberOpen_comp (h3 : (N : ZMod 3) ≠ 0) {K : Type} [Field K]
    (a : modularThreeDVR →+* K) (hK : (N : K) ≠ 0) :
    modularCanonicalThreeFiberOpen N h3 a hK ≫ pullback.fst _ (modularCanonicalThreeStructure N h3) =
      structureMap N K := by
  rw [← modularCanonicalThreeFiber_iso_comp N h3 a hK]
  simp only [modularCanonicalThreeFiberOpen, Category.assoc, Iso.inv_hom_id_assoc, openToModularJLineFiber_comp]

#print axioms modularThreeResidueFieldIso_comp
#print axioms modularCanonicalThreeStructure_smooth_proper
#print axioms modularCanonicalThreeFiber_iso_comp
#print axioms modularCanonicalThreeFiberOpen_comp

end
end NajmanSupersingular.YOneModel
