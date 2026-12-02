import GonalityDVRConcreteFibres
import ModularCanonicalThreeAgreement
import DensityTernaryThreshold

/-!
# Gonality specialization on the actual three-local canonical modular curves
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization
open scoped nonZeroDivisors

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : CharP TernaryGeom 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) TernaryGeom).injective 3

local notation "DVR3" => modularThreeDVR

/-- The finite map from the three-local modular curve to the three-local projective j-line. -/
def densityModularThreeJMap (n : ℕ) : densityModularThreeModel n ⟶ projectiveLine DVR3 :=
  let N := towerLevel n
  letI : Algebra (PrimeToLevelRing N) DVR3 := (modularThreeBaseRingMap N (primeThreeLevel_nonzero n)).toAlgebra
  (pullbackSymmetry (modularNormalizationStructure N) (Spec.algebraMap (PrimeToLevelRing N) DVR3)).inv ≫
    baseChangedModularNormalizationToJLine N DVR3

theorem densityModularThreeJMap_isFinite (n : ℕ) : IsFinite (densityModularThreeJMap n) := by
  let N := towerLevel n
  let : Algebra (PrimeToLevelRing N) DVR3 := (modularThreeBaseRingMap N (primeThreeLevel_nonzero n)).toAlgebra
  have := baseChangedModularNormalizationToJLine_isFinite N DVR3 (towerLevel_ge_four n)
  unfold densityModularThreeJMap
  infer_instance

@[reassoc]
theorem densityModularThreeJMap_comp (n : ℕ) :
    densityModularThreeJMap n ≫ (projectiveLine DVR3 ↘ Spec (.of DVR3)) =
      densityModularThreeStructure n := by
  unfold densityModularThreeJMap
  simp [baseChangedModularNormalizationToJLine_comp, densityModularThreeStructure,
    modularCanonicalThreeStructure, Spec.algebraMap, modularThreeBaseMap]

/-- The `𝔽₃`-valued closed point of the three-local base. -/
abbrev densityThreeClosedBase : baseField (ZMod 3) ⟶ Spec (.of DVR3) :=
  Spec.map (CommRingCat.ofHom modularThreeResidueMap)

/-- The actual closed fibre over `𝔽₃`. -/
abbrev densityModularThreeClosed (n : ℕ) :=
  pullback densityThreeClosedBase (densityModularThreeStructure n)

abbrev densityModularThreeClosedStructure (n : ℕ) :
    densityModularThreeClosed n ⟶ baseField (ZMod 3) := pullback.fst _ _

/-- The fine modular open of the `𝔽₃`-valued closed fibre. -/
def densityModularThreeClosedOpen (n : ℕ) :
    geometricCurve (towerLevel n) (ZMod 3) ⟶ densityModularThreeClosed n :=
  modularCanonicalThreeFiberOpen (towerLevel n) (primeThreeLevel_nonzero n)
    modularThreeResidueMap (primeThreeLevel_nonzero n)

theorem densityModularThreeClosedOpen_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (densityModularThreeClosedOpen n) :=
  modularCanonicalThreeFiberOpen_isOpenImmersion (towerLevel n) (towerLevel_ge_four n)
    (primeThreeLevel_nonzero n) modularThreeResidueMap (primeThreeLevel_nonzero n)

@[reassoc]
theorem densityModularThreeClosedOpen_comp (n : ℕ) :
    densityModularThreeClosedOpen n ≫ densityModularThreeClosedStructure n =
      structureMap (towerLevel n) (ZMod 3) :=
  modularCanonicalThreeFiberOpen_comp (towerLevel n) (primeThreeLevel_nonzero n)
    modularThreeResidueMap (primeThreeLevel_nonzero n)

local instance (n : ℕ) : GeometricallyIntegral (densityModularThreeGenericStructure n) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (densityModularThreeStructure_good n).2.2

local instance (n : ℕ) : GeometricallyIntegral (densityModularThreeClosedStructure n) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (densityModularThreeStructure_good n).2.2

local instance (n : ℕ) : GeometricallyIntegral (densityModularThreeNineStructure n) :=
  (densityModularThreeNineStructure_good n).2.2

local instance (n : ℕ) : GeometricallyIntegral
    (pullback.snd (densityModularThreeNineStructure n) ternaryBaseChange) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) (densityModularThreeNineStructure_good n).2.2

/-- Rational gonality of the actual generic modular curve. -/
abbrev densityModularThreeRationalGonality (n : ℕ) :=
  fieldMorphismGonality (densityModularThreeGenericStructure n)

/-- Arithmetic gonality of the actual closed modular curve over `𝔽₃`. -/
abbrev densityModularThreeClosedGonality (n : ℕ) :=
  fieldMorphismGonality (densityModularThreeClosedStructure n)

/-- Geometric gonality of the closed modular curve used in the density argument. -/
abbrev densityModularThreeGeometricGonality (n : ℕ) :=
  fieldMorphismGonality (pullback.snd (densityModularThreeNineStructure n) ternaryBaseChange)

/-- Specializing the canonical modular curve at three does not increase its arithmetic gonality. -/
theorem densityModularThreeClosedGonality_le_rational (n : ℕ) :
    densityModularThreeClosedGonality n ≤ densityModularThreeRationalGonality n := by
  let X := densityModularThreeModel n
  let f := densityModularThreeStructure n
  let _ : X.Over (Spec (.of DVR3)) := ⟨f⟩
  have hf : SmoothOfRelativeDimension 1 (X ↘ Spec (.of DVR3)) :=
    (densityModularThreeStructure_good n).1
  have hp : IsProper (X ↘ Spec (.of DVR3)) := (densityModularThreeStructure_good n).2.1
  have hi : GeometricallyIntegral (X ↘ Spec (.of DVR3)) := (densityModularThreeStructure_good n).2.2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible DVR3
  have : IsRegularLocalRing DVR3 := TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
    (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero) ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ)
  let j := densityModularThreeJMap n
  have : IsFinite j := densityModularThreeJMap_isFinite n
  have : j.IsOver (Spec (.of DVR3)) := ⟨densityModularThreeJMap_comp n⟩
  let : Algebra DVR3 (ZMod 3) := modularThreeResidueMap.toAlgebra
  let e₃ : ResidueField DVR3 ≃ₐ[DVR3] ZMod 3 :=
    AlgEquiv.ofRingEquiv (f := modularThreeResidueFieldIso) fun r ↦
      congrArg (fun a : DVR3 →+* ZMod 3 ↦ a r) modularThreeResidueFieldIso_comp
  have hs₀ := fieldMorphismGonality_primeFiber_eq_of_algEquiv (X := X)
    ((closedPrimeResidueAlgEquiv DVR3).trans e₃)
  have hη₀ := fieldMorphismGonality_primeFiber_eq_of_algEquiv (X := X) (p := (⊥ : PrimeSpectrum DVR3))
    (IsLocalization.algEquiv (nonZeroDivisors DVR3) ((⊥ : Ideal DVR3).ResidueField) ℚ)
  have hpull (K : Type) [Field K] [Algebra DVR3 K] :
      IsProper (algebraFieldFiberStructure (R := DVR3) X K) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (X ↘ Spec (.of DVR3)) _) hp
  have hpure (K : Type) [Field K] [Algebra DVR3 K] :
      SmoothOfRelativeDimension 1 (algebraFieldFiberStructure (R := DVR3) X K) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (X ↘ Spec (.of DVR3)) _) hf
  have hs₁ : densityModularThreeClosedGonality n =
      fieldMorphismGonality (algebraFieldFiberStructure (R := DVR3) X (ZMod 3)) :=
    fieldMorphismGonality_eq_of_isoOver (pullbackSymmetry densityThreeClosedBase f)
      (pullbackSymmetry_hom_comp_snd densityThreeClosedBase f)
  have hη₁ : densityModularThreeRationalGonality n = fieldMorphismGonality (algebraFieldFiberStructure (R := DVR3) X ℚ) :=
    fieldMorphismGonality_eq_of_isoOver (pullbackSymmetry densityThreeGenericBase f)
      (pullbackSymmetry_hom_comp_snd densityThreeGenericBase f)
  rw [hs₁, hη₁, hs₀, hη₀]
  exact gonality_le_of_finiteToProjectiveLine_dvr j

/-- The geometric closed fibre used for Frobenius agreement has gonality at most the
gonality of the rational generic fibre. -/
theorem densityModularThreeGeometricGonality_le_rational (n : ℕ) :
    densityModularThreeGeometricGonality n ≤ densityModularThreeRationalGonality n := by
  let N := towerLevel n
  let h3 := primeThreeLevel_nonzero n
  let h9 := towerLevel_nonzero_char_three n TernaryNine
  let e₃ := modularCanonicalThreeFiber_iso N h3 modularThreeResidueMap h3
  let e₉ := modularCanonicalThreeFiber_iso N h3
    ((algebraMap (ZMod 3) TernaryNine).comp modularThreeResidueMap) h9
  let c₃ := modularJLineFiberStructure N (ZMod 3) h3
  let c₉ := modularJLineFiberStructure N TernaryNine h9
  have hev : 2 ∣ N := dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero n)) _
  have h4 : 4 ≤ N := towerLevel_ge_four n
  have h := modularJLineFiberMapOfField_isPullback N (algebraMap (ZMod 3) TernaryNine) h3 h9
  have hi : GeometricallyIntegral c₃ := modularJLineFiber_f3_geometricallyIntegral N h4 hev h3
  have : GeometricallyIntegral c₉ := MorphismProperty.of_isPullback h hi
  have : IsProper c₃ := modularJLineFiberStructure_isProper N h4 (ZMod 3) h3
  have : IsProper c₉ := MorphismProperty.of_isPullback h inferInstance
  have : SmoothOfRelativeDimension 1 c₃ :=
    modularJLineFiberStructure_smoothOfRelativeDimension N h4 hev (ZMod 3) h3
  have : SmoothOfRelativeDimension 1 c₉ := MorphismProperty.of_isPullback h inferInstance
  have hs₃ : densityModularThreeClosedGonality n = fieldMorphismGonality c₃ :=
    fieldMorphismGonality_eq_of_isoOver e₃ (modularCanonicalThreeFiber_iso_comp ..)
  have hs₉ : fieldMorphismGonality (densityModularThreeNineStructure n) = fieldMorphismGonality c₉ :=
    fieldMorphismGonality_eq_of_isoOver e₉ (modularCanonicalThreeFiber_iso_comp ..)
  obtain ⟨hs, hp, -⟩ := densityModularThreeNineStructure_good n
  have hGeom : densityModularThreeGeometricGonality n ≤
      fieldMorphismGonality (densityModularThreeNineStructure n) :=
    fieldMorphismGonality_le_of_isPullback (IsPullback.of_hasPullback _ _)
  rw [hs₉] at hGeom
  exact hGeom.trans ((fieldMorphismGonality_le_of_isPullback h).trans
    (hs₃ ▸ densityModularThreeClosedGonality_le_rational n))

/-- The numerical density threshold is the strict inequality used in the modular
gonality estimate and the low-degree Abel argument. -/
theorem densityThreshold_lt_ternaryJordanTotient_half (n d : ℕ)
    (hd : 96 * d < 684 * (3 * 4 ^ n)) :
    96 * (d : ℚ) < (ArithmeticFunction.jordanTotient 2 (towerLevel n) : ℚ) / 2 := by
  have hq : 96 * (d : ℚ) < 684 * (3 * (4 : ℚ) ^ n) := by exact_mod_cast hd
  rw [jordanTotient_towerLevel]
  push_cast
  linarith

/-- The paper's threshold lies below the geometric gonality of the actual closed fibre. -/
theorem densityModularThree_degree_lt_geometricGonality (n d : ℕ)
    (hd : 96 * d < 684 * (3 * 4 ^ n)) :
    d < densityModularThreeGeometricGonality n := by
  have := densityModularThreeNineOpen_isOpenImmersion n
  have : IsIntegral (pullback (densityModularThreeNineStructure n) ternaryBaseChange) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)
  exact ternaryCompactification_degree_lt_gonality n
    (densityModularThreeNineStructure n) (densityModularThreeNineOpen n)
    (densityModularThreeNineOpen_comp n) d (densityThreshold_lt_ternaryJordanTotient_half n d hd)

/-- The same bound implies the rational gonality premise of Lemma 4.1. -/
theorem densityModularThree_degree_lt_rationalGonality (n d : ℕ)
    (hd : 96 * d < 684 * (3 * 4 ^ n)) :
    d < densityModularThreeRationalGonality n :=
  (densityModularThree_degree_lt_geometricGonality n d hd).trans_le
    (densityModularThreeGeometricGonality_le_rational n)

#print axioms densityModularThreeJMap_isFinite
#print axioms densityModularThreeJMap_comp
#print axioms densityThreshold_lt_ternaryJordanTotient_half
#print axioms densityModularThreeClosedGonality_le_rational
#print axioms densityModularThreeGeometricGonality_le_rational
#print axioms densityModularThree_degree_lt_geometricGonality
#print axioms densityModularThree_degree_lt_rationalGonality

end
end NajmanSupersingular.YOneModel
