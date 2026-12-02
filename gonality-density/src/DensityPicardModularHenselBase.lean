import DensityPicardArithmeticPointed
import TauCeti.RingTheory.Henselization.Noetherian
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.IsHenselization

/-!
# The ordinary Henselization of the arithmetic DVR at three

The modular model over the ordinary Henselization retains the
three-element residue field. The coefficient maps agree with reduction
on the original arithmetic DVR.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

local notation "R" => modularThreeDVR

/-- The ordinary Henselization of the arithmetic DVR at three. -/
abbrev modularThreeHenselDVR := Henselization.algebra (maximalIdeal modularThreeDVR)

local notation "T" => modularThreeHenselDVR

instance modularThreeHenselDVR_isDomain : IsDomain T :=
  (StrictHenselization.fromHenselizationAlgEquiv R).toRingEquiv.toMulEquiv.isDomain _

/-- The coefficient map from the ordinary Henselization to the original
arithmetic base on spectra. -/
abbrev densityThreeHenselBase : Spec (.of T) ⟶ Spec (.of R) := Spec.algebraMap R T

/-- The ordinary Henselization at three is a discrete valuation ring. -/
theorem modularThreeHenselDVR_isDiscreteValuationRing : IsDiscreteValuationRing T :=
  IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq
    (Henselization.maximalIdeal_eq_extended (maximalIdeal R)).symm

/-- The usual map from the ordinary Henselization to the three-element
residue field identifies its residue field with `ZMod 3`. -/
def modularThreeHenselResidueFieldIso : ResidueField T ≃+* ZMod 3 :=
  (Henselization.residueFieldEquiv R).symm.toRingEquiv.trans modularThreeResidueFieldIso

/-- Residue reduction along the ordinary Henselization agrees with the
original arithmetic reduction map. -/
theorem modularThreeHenselResidueFieldIso_comp :
    (modularThreeHenselResidueFieldIso.toRingHom.comp (residue T)).comp (algebraMap R T) =
      modularThreeResidueMap := by
  ext r
  change modularThreeResidueFieldIso ((Henselization.residueFieldEquiv R).symm
    (residue T (algebraMap R T r))) = modularThreeResidueMap r
  rw [← Henselization.residueFieldEquiv_residue, AlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun modularThreeResidueFieldIso_comp r

/-- The `F₃`-valued point of the Henselian base. -/
abbrev densityThreeHenselF3Base : Spec (.of (ZMod 3)) ⟶ Spec (.of T) :=
  Spec.map (CommRingCat.ofHom (modularThreeHenselResidueFieldIso.toRingHom.comp (residue T)))

theorem densityThreeHenselF3Base_comp :
    densityThreeHenselF3Base ≫ densityThreeHenselBase =
      Spec.map (CommRingCat.ofHom modularThreeResidueMap) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, modularThreeHenselResidueFieldIso_comp]

/-- The residue point of the Henselian DVR, over the residue field of
the original arithmetic DVR. -/
abbrev densityThreeHenselClosedBase :
    Spec (.of (ResidueField R)) ⟶ Spec (.of T) :=
  Spec.map (CommRingCat.ofHom (Henselization.toResidueField R).toRingHom)

theorem densityThreeHenselClosedBase_comp :
    densityThreeHenselClosedBase ≫ densityThreeHenselBase =
      Spec.algebraMap R (ResidueField R) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (fun r ↦ (Henselization.toResidueField R).commutes r))

set_option backward.isDefEq.respectTransparency false in
/-- A characteristic-zero field-valued point over the Henselian DVR
passes through the original rational generic point. -/
theorem densityThreeHenselGenericBase_comp (K : Type) [Field K] [CharZero K] [Algebra T K] :
    Spec.algebraMap T K ≫ densityThreeHenselBase =
      Spec.algebraMap ℚ K ≫ densityThreeGenericBase := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext modularThreePrime.asIdeal.primeCompl
  exact Subsingleton.elim _ _

/-- The actual modular curve over the ordinary Henselization. -/
abbrev densityModularThreeHenselModel (k : ℕ) :=
  pullback densityThreeHenselBase (densityModularThreeStructure k)

/-- Its structure morphism over the Henselian DVR. -/
abbrev densityModularThreeHenselStructure (k : ℕ) :
    densityModularThreeHenselModel k ⟶ Spec (.of T) := pullback.fst _ _

theorem densityModularThreeHenselStructure_good (k : ℕ) :
    SmoothOfRelativeDimension 1 (densityModularThreeHenselStructure k) ∧
      IsProper (densityModularThreeHenselStructure k) ∧
      GeometricallyIntegral (densityModularThreeHenselStructure k) := by
  obtain ⟨hs, hp, hi⟩ := densityModularThreeStructure_good k
  have h := (IsPullback.of_hasPullback densityThreeHenselBase (densityModularThreeStructure k)).flip
  exact ⟨MorphismProperty.of_isPullback h hs, MorphismProperty.of_isPullback h hp,
    MorphismProperty.of_isPullback h hi⟩

/-- The pointed modular model over the Henselian DVR. -/
theorem exists_densityModularThreeHensel_section (k : ℕ) :
    ∃ a : Spec (.of T) ⟶ densityModularThreeHenselModel k,
      a ≫ densityModularThreeHenselStructure k = 𝟙 _ := by
  let a := densityModularThreePicardSection k
  have ha : a ≫ densityModularThreeStructure k = 𝟙 _ := densityModularThreePicardSection_comp k
  exact ⟨pullback.lift (𝟙 _) (densityThreeHenselBase ≫ a)
    (by rw [Category.id_comp, Category.assoc, ha, Category.comp_id]), pullback.lift_fst _ _ _⟩

#print axioms modularThreeHenselDVR_isDiscreteValuationRing
#print axioms modularThreeHenselResidueFieldIso_comp
#print axioms densityThreeHenselF3Base_comp
#print axioms densityThreeHenselClosedBase_comp
#print axioms densityThreeHenselGenericBase_comp
#print axioms densityModularThreeHenselStructure_good
#print axioms exists_densityModularThreeHensel_section

end
end GonalityDensity
