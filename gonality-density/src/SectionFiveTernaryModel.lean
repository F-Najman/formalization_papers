import SectionFiveExtension
import ModularCanonicalThreeFamily
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! # The three-local modular model at even level -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry RationalYOneCompactification SporadicIsogenyDescent
open GonalityDensity NajmanSupersingular.YOneModel

namespace SectionFive.Ternary

noncomputable section

variable (N : ℕ) [NeZero N] (h3 : ¬ 3 ∣ N)

local notation "R" => modularThreeDVR

theorem level_nonzero_mod_three (M : ℕ) (h : ¬ 3 ∣ M) : (M : ZMod 3) ≠ 0 :=
  fun hz ↦ h ((ZMod.natCast_eq_zero_iff M 3).mp hz)

/-- The canonical modular normalization over the localization of the integers at three. -/
abbrev model := modularCanonicalThreeModel N (level_nonzero_mod_three N h3)

abbrev modelStructure : model N h3 ⟶ Spec (.of R) :=
  modularCanonicalThreeStructure N (level_nonzero_mod_three N h3)

theorem model_good (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    SmoothOfRelativeDimension 1 (modelStructure N h3) ∧
      IsProper (modelStructure N h3) ∧ GeometricallyIntegral (modelStructure N h3) := by
  let h := level_nonzero_mod_three N h3
  obtain ⟨hs, hp⟩ := modularCanonicalThreeStructure_smooth_proper N hN hEven h
  exact ⟨hs, hp, modularCanonicalThreeStructure_geometricallyIntegral N hN hEven h⟩

/-- The finite modular map to the projective j-line over the arithmetic base. -/
def modelJMap : model N h3 ⟶ projectiveLine R :=
  letI : Algebra (PrimeToLevelRing N) R := (modularThreeBaseRingMap N (level_nonzero_mod_three N h3)).toAlgebra
  (pullbackSymmetry (modularNormalizationStructure N) (Spec.algebraMap (PrimeToLevelRing N) R)).inv ≫
    baseChangedModularNormalizationToJLine N R

theorem modelJMap_isFinite (hN : 4 ≤ N) : IsFinite (modelJMap N h3) := by
  let : Algebra (PrimeToLevelRing N) R := (modularThreeBaseRingMap N (level_nonzero_mod_three N h3)).toAlgebra
  have := baseChangedModularNormalizationToJLine_isFinite N R hN
  unfold modelJMap
  infer_instance

@[reassoc (attr := simp)]
theorem modelJMap_comp : modelJMap N h3 ≫ (projectiveLine R ↘ Spec (.of R)) = modelStructure N h3 := by
  unfold modelJMap
  simp [baseChangedModularNormalizationToJLine_comp, modelStructure,
    modularCanonicalThreeStructure, Spec.algebraMap, modularThreeBaseMap]

section FieldFibre

variable {K : Type} [Field K] (a : R →+* K)

abbrev fieldFibre := pullback (Spec.map (CommRingCat.ofHom a)) (modelStructure N h3)

abbrev fieldFibreStructure : fieldFibre N h3 a ⟶ baseField K := pullback.fst _ _

theorem fieldFibre_good (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    SmoothOfRelativeDimension 1 (fieldFibreStructure N h3 a) ∧
      IsProper (fieldFibreStructure N h3 a) ∧ GeometricallyIntegral (fieldFibreStructure N h3 a) := by
  obtain ⟨hs, hp, hi⟩ := model_good N h3 hN hEven
  have h := (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom a)) (modelStructure N h3)).flip
  exact ⟨MorphismProperty.of_isPullback h hs, MorphismProperty.of_isPullback h hp,
    MorphismProperty.of_isPullback h hi⟩

/-- The fine modular open inside the field fibre of the arithmetic normalization. -/
def fieldFibreOpen (hK : (N : K) ≠ 0) : geometricCurve N K ⟶ fieldFibre N h3 a :=
  modularCanonicalThreeFiberOpen N (level_nonzero_mod_three N h3) a hK

theorem fieldFibreOpen_isOpenImmersion (hN : 4 ≤ N) (hK : (N : K) ≠ 0) :
    IsOpenImmersion (fieldFibreOpen N h3 a hK) :=
  modularCanonicalThreeFiberOpen_isOpenImmersion N hN (level_nonzero_mod_three N h3) a hK

@[reassoc (attr := simp)]
theorem fieldFibreOpen_comp (hK : (N : K) ≠ 0) :
    fieldFibreOpen N h3 a hK ≫ fieldFibreStructure N h3 a = structureMap N K :=
  modularCanonicalThreeFiberOpen_comp N (level_nonzero_mod_three N h3) a hK

end FieldFibre

abbrev generic := fieldFibre N h3 (algebraMap R ℚ)

abbrev genericStructure : generic N h3 ⟶ Spec (.of ℚ) :=
  fieldFibreStructure N h3 (algebraMap R ℚ)

/-- The generic fine open expressed as the rational open used by the Section 5 lift map. -/
def genericOpen : rationalYOne N ⟶ generic N h3 :=
  (productIso N (baseField ℚ)).inv ≫ fieldFibreOpen N h3 (algebraMap R ℚ)
    (Nat.cast_ne_zero.mpr (NeZero.ne N))

theorem genericOpen_isOpenImmersion (hN : 4 ≤ N) : IsOpenImmersion (genericOpen N h3) := by
  have := fieldFibreOpen_isOpenImmersion N h3 (algebraMap R ℚ) hN
    (Nat.cast_ne_zero.mpr (NeZero.ne N))
  unfold genericOpen
  infer_instance

@[reassoc (attr := simp)]
theorem genericOpen_comp : genericOpen N h3 ≫ genericStructure N h3 = rationalStructureMap N := by
  unfold genericOpen genericStructure
  rw [Category.assoc, fieldFibreOpen_comp]
  let e := productIso N (baseField ℚ)
  have h : e.hom ≫ prod.fst = structureMap N ℚ := prod.lift_fst _ _
  rw [← h, Iso.inv_hom_id_assoc]

instance genericOver : (generic N h3).Over (Spec (.of ℚ)) := ⟨genericStructure N h3⟩

set_option backward.isDefEq.respectTransparency false in
private theorem generic_regularCurve (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    (generic N h3).IsCurveOver ℚ ∧ TauCeti.AlgebraicGeometry.IsRegular (generic N h3) := by
  let X := generic N h3
  let q := genericStructure N h3
  obtain ⟨hs, hp, hi⟩ := fieldFibre_good N h3 (algebraMap R ℚ) hN hEven
  have : SmoothOfRelativeDimension 1 q := hs
  have : GeometricallyIntegral q := hi
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProper (X ↘ Spec (.of ℚ)) := hp
  have : Smooth q := SmoothOfRelativeDimension.smooth (n := 1) (f := q)
  exact ⟨⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension q⟩,
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth q⟩

/-- The Section 5 curve and the generic fibre of the actual arithmetic model share their
rational fine modular open. -/
def curveIso (hN : 4 ≤ N) (hEven : 2 ∣ N) : SectionFive.curve N hN ≅ generic N h3 := by
  have := (generic_regularCurve N h3 hN hEven).1
  have := (generic_regularCurve N h3 hN hEven).2
  have := genericOpen_isOpenImmersion N h3 hN
  let := SectionFive.rationalOpenIntegral N hN
  exact normalizedCurveIsoOfOpen N hN (genericOpen N h3) (genericOpen_comp N h3)

@[reassoc (attr := simp)]
theorem inclusion_curveIso (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    SectionFive.inclusion N hN ≫ (curveIso N h3 hN hEven).hom = genericOpen N h3 := by
  have := (generic_regularCurve N h3 hN hEven).1
  have := (generic_regularCurve N h3 hN hEven).2
  have := genericOpen_isOpenImmersion N h3 hN
  let := SectionFive.rationalOpenIntegral N hN
  exact openToNormalizedCurve_comp_isoOfOpen N hN (genericOpen N h3) (genericOpen_comp N h3)

@[reassoc (attr := simp)]
theorem curveIso_comp (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    (curveIso N h3 hN hEven).hom ≫ genericStructure N h3 =
      SectionFive.curve N hN ↘ Spec (.of ℚ) := by
  have h : (curveIso N h3 hN hEven).hom.IsOver (Spec (.of ℚ)) := by
    dsimp [curveIso, normalizedCurveIsoOfOpen]
    infer_instance
  exact HomIsOver.comp_over

/-- A degree bound on the rational fibre holds on the Section 5 compactification. -/
theorem densityBound_curve_iff (hN : 4 ≤ N) (hEven : 2 ∣ N) (a c : ℕ) :
    SporadicLifts.DensityBound (SectionFive.curve N hN ↘ Spec (.of ℚ)) a c ↔
      SporadicLifts.DensityBound (genericStructure N h3) a c := by
  let e := curveIso N h3 hN hEven
  let p := genericStructure N h3
  have : IsProper p := (fieldFibre_good N h3 (algebraMap R ℚ) hN hEven).2.1
  have := LocallyOfFiniteType.jacobsonSpace p
  have hr : Set.range e.hom = Set.univ := Set.range_eq_univ.mpr e.hom.homeomorph.surjective
  have hb : (Set.range e.hom)ᶜ.Finite := by simp [hr]
  simpa only [e, p, curveIso_comp] using
    SporadicCompactification.densityBound_openImmersion_iff p e.hom hb a c

#print axioms model_good
#print axioms modelJMap_isFinite
#print axioms modelJMap_comp
#print axioms fieldFibre_good
#print axioms fieldFibreOpen_comp
#print axioms inclusion_curveIso
#print axioms curveIso_comp
#print axioms densityBound_curve_iff

end
end SectionFive.Ternary
