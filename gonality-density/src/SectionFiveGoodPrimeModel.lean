import SectionFiveExtension
import ModularCanonicalThreeIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! # The canonical model over the integers localized at a good prime -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing IsDedekindDomain
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open RationalYOneCompactification SporadicIsogenyDescent NajmanSupersingular.YOneModel

namespace SectionFive.GoodPrime

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- The prime of `ℤ` with residue field `ZMod p`. -/
def prime : HeightOneSpectrum ℤ where
  asIdeal := RingHom.ker (Int.castRingHom (ZMod p))
  isPrime := RingHom.ker_isPrime _
  ne_bot := by
    intro h
    have hm : (p : ℤ) ∈ RingHom.ker (Int.castRingHom (ZMod p)) := by simp
    rw [h, Ideal.mem_bot, Int.natCast_eq_zero] at hm
    exact (Fact.out : p.Prime).ne_zero hm

/-- The localization `ℤ_(p)`. -/
abbrev DVR := Localization.AtPrime (prime p).asIdeal

instance : IsDiscreteValuationRing (DVR p) := (prime p).isDiscreteValuationRing_localizationAtPrime

instance : CharZero (DVR p) := by
  have : (prime p).asIdeal.IsPrime := (prime p).isPrime
  exact charZero_of_injective_algebraMap
    (IsLocalization.injective _ (prime p).asIdeal.primeCompl_le_nonZeroDivisors)

def reduction : DVR p →+* ZMod p :=
  IsLocalization.lift (M := (prime p).asIdeal.primeCompl) (g := Int.castRingHom (ZMod p))
    fun s ↦ isUnit_iff_ne_zero.mpr (fun hz ↦ s.property (RingHom.mem_ker.mpr hz))

theorem reduction_surjective : Function.Surjective (reduction p) := by
  intro x
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective x
  refine ⟨algebraMap ℤ (DVR p) r, ?_⟩
  rw [reduction, IsLocalization.lift_eq]
  exact hr

def residueFieldIso : ResidueField (DVR p) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (IsLocalRing.ker_eq_maximalIdeal _ (reduction_surjective p)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (reduction_surjective p))

variable (N : ℕ) [NeZero N] (hp : ¬ p ∣ N)

local notation "R" => DVR p
local notation "B" => PrimeToLevelRing N

private theorem level_nonzero (M : ℕ) (h : ¬ p ∣ M) : (M : ZMod p) ≠ 0 :=
  fun hz ↦ h ((ZMod.natCast_eq_zero_iff M p).mp hz)

/-- The coefficient map determined by inverting the level at a good prime. -/
def coefficientMap : B →+* R :=
  IsLocalization.Away.lift (N : ℤ) (g := algebraMap ℤ R) <|
    (IsLocalization.AtPrime.isUnit_to_map_iff R (prime p).asIdeal _).mpr
      (fun h ↦ level_nonzero p N hp (by simpa using RingHom.mem_ker.mp h))

abbrev baseMap := Spec.map (CommRingCat.ofHom (coefficientMap p N hp))

abbrev model := pullback (baseMap p N hp) (modularNormalizationStructure N)

abbrev modelStructure : model p N hp ⟶ Spec (.of R) := pullback.fst _ _

/-- The map to the projective j-line, at every level at least four prime to `p`. -/
def modelJMap : model p N hp ⟶ projectiveLine R :=
  letI : Algebra B R := (coefficientMap p N hp).toAlgebra
  (pullbackSymmetry (modularNormalizationStructure N) (Spec.algebraMap B R)).inv ≫
    baseChangedModularNormalizationToJLine N R

theorem modelJMap_isFinite (hN : 4 ≤ N) : IsFinite (modelJMap p N hp) := by
  let : Algebra B R := (coefficientMap p N hp).toAlgebra
  have := baseChangedModularNormalizationToJLine_isFinite N R hN
  unfold modelJMap
  infer_instance

@[reassoc (attr := simp)]
theorem modelJMap_comp : modelJMap p N hp ≫ (projectiveLine R ↘ Spec (.of R)) = modelStructure p N hp := by
  unfold modelJMap
  simp [baseChangedModularNormalizationToJLine_comp, modelStructure, Spec.algebraMap, baseMap]

/-- Properness and flatness of the arithmetic normalization, including at odd levels. -/
theorem model_proper_flat (hN : 4 ≤ N) :
    IsProper (modelStructure p N hp) ∧ Flat (modelStructure p N hp) := by
  have h := (IsPullback.of_hasPullback (baseMap p N hp) (modularNormalizationStructure N)).flip
  exact ⟨MorphismProperty.of_isPullback h (modularNormalizationStructure_isProper N hN),
    MorphismProperty.of_isPullback h (normalizedModularJLine_flat N hN)⟩

section Fibre

variable {K : Type} [Field K] (a : DVR p →+* K)

abbrev fieldBase (q : ℕ) [Fact q.Prime] {L : Type} [Field L] (b : DVR q →+* L) :
    baseField L ⟶ Spec (.of (DVR q)) := Spec.map (@CommRingCat.ofHom (DVR q) L _ _ b)

abbrev fieldFibre : Scheme := pullback (fieldBase p (L := K) a) (modelStructure p N hp)

abbrev fieldFibreStructure : fieldFibre p N hp a ⟶ baseField K := pullback.fst _ _

private theorem baseMap_comp (hK : (N : K) ≠ 0) :
    fieldBase p a ≫ baseMap p N hp = toLevelInvertBase N K hK := by
  unfold fieldBase baseMap toLevelInvertBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun b : B →+* K ↦ Spec.map (CommRingCat.ofHom b))
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  exact Subsingleton.elim _ _

def fieldFibreIso (hK : (N : K) ≠ 0) : fieldFibre p N hp a ≅ modularJLineFiber N K hK :=
  pullbackRightPullbackFstIso (baseMap p N hp) (modularNormalizationStructure N)
      (fieldBase p a) ≪≫
    pullback.congrHom (baseMap_comp p N hp a hK) rfl ≪≫ pullbackSymmetry _ _

@[reassoc (attr := simp)]
theorem fieldFibreIso_comp (hK : (N : K) ≠ 0) :
    (fieldFibreIso p N hp a hK).hom ≫ modularJLineFiberStructure N K hK = fieldFibreStructure p N hp a := by
  unfold fieldFibreIso
  simp [pullback.congrHom]

/-- The fine modular open maps to the field fibre of the arithmetic normalization. -/
def fieldFibreOpen (hK : (N : K) ≠ 0) : geometricCurve N K ⟶ fieldFibre p N hp a :=
  openToModularJLineFiber N K hK ≫ (fieldFibreIso p N hp a hK).inv

theorem fieldFibreOpen_isOpenImmersion (hN : 4 ≤ N) (hK : (N : K) ≠ 0) :
    IsOpenImmersion (fieldFibreOpen p N hp a hK) := by
  have := openToModularJLineFiber_isOpenImmersion N hN K hK
  unfold fieldFibreOpen
  infer_instance

@[reassoc (attr := simp)]
theorem fieldFibreOpen_comp (hK : (N : K) ≠ 0) :
    fieldFibreOpen p N hp a hK ≫ fieldFibreStructure p N hp a = structureMap N K := by
  rw [fieldFibreOpen, Category.assoc, ← fieldFibreIso_comp p N hp a hK, Iso.inv_hom_id_assoc,
    openToModularJLineFiber_comp]

end Fibre

include hp in
omit [NeZero N] in
private theorem level_nonzero_of_algebra (K : Type) [Field K] [Algebra R K] : (N : K) ≠ 0 := by
  have h : IsUnit (N : B) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B) (N : ℤ)
  exact (show IsUnit (N : K) from by
    simpa only [map_natCast] using (h.map (coefficientMap p N hp)).map (algebraMap R K)).ne_zero

private theorem special_geometricallyIntegral (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    GeometricallyIntegral (modularJLineFiberStructure N (ZMod p) (level_nonzero p N hp)) := by
  let Ω := AlgebraicClosure (ResidueField R)
  let e : ZMod p →+* Ω := (algebraMap (ResidueField R) Ω).comp (residueFieldIso p).symm.toRingHom
  let : Finite (ResidueField R) := Finite.of_injective _ (residueFieldIso p).injective
  have : IsLocalHom (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R (ResidueField R) Ω]
    exact RingHom.isLocalHom_comp (algebraMap (ResidueField R) Ω) (residue R)
  let T := StrictHenselization.algebra R Ω
  let r := StrictHenselization.toTarget R Ω
  let : Algebra B T := ((algebraMap R T).comp (coefficientMap p N hp)).toAlgebra
  let : Algebra T Ω := r.toRingHom.toAlgebra
  have : Module.FaithfullyFlat R T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : CharZero T := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R T)
  have hΩ : (N : Ω) ≠ 0 := by
    rw [← map_natCast e]
    exact (map_ne_zero e).mpr (level_nonzero p N hp)
  let f := modularJLineFiberStructure N Ω hΩ
  have : ConnectedSpace (modularJLineFiber N Ω hΩ) :=
    modularJLineFiber_connectedSpace_of_DVR_lift N hN hEven T Ω
      (StrictHenselization.toTarget_surjective R Ω) hΩ
  have : Smooth f := modularJLineFiber_smooth N hN hEven Ω hΩ
  have := LocallyOfFiniteType.jacobsonSpace f
  have hDense : Dense (closedPoints (modularJLineFiber N Ω hΩ)) :=
    dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨x, hx⟩ := hDense.nonempty
  have hI : GeometricallyIntegral f :=
    Smooth.geometricallyIntegral_of_section (pointOfClosedPoint_comp f x hx)
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (modularJLineFiberMapOfField_isPullback N e (level_nonzero p N hp) hΩ).flip
    (show Surjective (Spec.map (CommRingCat.ofHom e)) from inferInstance) hI

/-- For even levels, the actual arithmetic normalization at any good prime is a smooth
proper relative curve with geometrically integral fibres. -/
theorem model_good (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    SmoothOfRelativeDimension 1 (modelStructure p N hp) ∧
      IsProper (modelStructure p N hp) ∧ GeometricallyIntegral (modelStructure p N hp) := by
  have h := (IsPullback.of_hasPullback (baseMap p N hp) (modularNormalizationStructure N)).flip
  refine ⟨MorphismProperty.of_isPullback h (modularNormalizationStructure_smoothOfRelativeDimension N hN hEven),
    (model_proper_flat p N hp hN).1, ⟨geometrically_iff_of_commRing.mpr ?_⟩⟩
  intro K _ _ Z x s hZ
  let a := algebraMap R K
  have hk : (N : K) ≠ 0 := level_nonzero_of_algebra p N hp K
  have hi : GeometricallyIntegral (modularJLineFiberStructure N K hk) := by
    by_cases hb : RingHom.ker a = ⊥
    · have hinj := (RingHom.injective_iff_ker_eq_bot a).mpr hb
      have : CharZero K := charZero_of_injective_algebraMap hinj
      exact modularJLineFiber_geometricallyIntegral_of_ratAlgebra N hN hEven K hk
    · have hP : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
      have hm : RingHom.ker a = maximalIdeal R := IsLocalRing.eq_maximalIdeal (hP.isMaximal hb)
      let aₚ : ZMod p →+* K :=
        (Ideal.Quotient.lift (maximalIdeal R) a (le_of_eq hm.symm)).comp (residueFieldIso p).symm.toRingHom
      exact MorphismProperty.of_isPullback
        (modularJLineFiberMapOfField_isPullback N aₚ (level_nonzero p N hp) hk)
        (special_geometricallyIntegral p N hp hN hEven)
  have : IsIntegral (modularJLineFiber N K hk) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (modularJLineFiberStructure N K hk)
  let e := hZ.flip.isoPullback ≪≫ fieldFibreIso p N hp a hk
  exact IsIntegral.of_isIso e.inv

#print axioms modelJMap_isFinite
#print axioms modelJMap_comp
#print axioms model_proper_flat
#print axioms fieldFibreOpen_comp
#print axioms model_good

end
end SectionFive.GoodPrime
