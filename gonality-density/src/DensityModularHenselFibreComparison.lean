import DensityPicardModularHenselBase
import ModularCanonicalThreeFibreJMaps

/-! # Comparison of the modular Henselian fibres -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "R" => modularThreeDVR
local notation "Rₕ" => modularThreeHenselDVR

local instance : IsDiscreteValuationRing Rₕ := modularThreeHenselDVR_isDiscreteValuationRing

/-- The fraction field of the ordinary Henselization. -/
abbrev modularThreeHenselFraction := FractionRing Rₕ

local notation "K" => modularThreeHenselFraction

local instance : Module.FaithfullyFlat R Rₕ := Module.FaithfullyFlat.of_flat_of_isLocalHom

local instance : CharZero R := modularThreeDVR_charZero

local instance : CharZero Rₕ :=
  charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R Rₕ)

instance modularThreeHenselFraction_charZero : CharZero K :=
  charZero_of_injective_algebraMap (IsFractionRing.injective Rₕ K)

abbrev densityThreeHenselGenericBase : Spec (.of K) ⟶ Spec (.of Rₕ) :=
  Spec.algebraMap Rₕ K

abbrev densityThreeHenselRationalBase : Spec (.of K) ⟶ Spec (.of ℚ) :=
  Spec.algebraMap ℚ K

@[reassoc]
theorem densityThreeHenselFractionBase_comp :
    densityThreeHenselGenericBase ≫ densityThreeHenselBase =
      densityThreeHenselRationalBase ≫ densityThreeGenericBase :=
  densityThreeHenselGenericBase_comp K

/-- The Henselian generic curve is the rational curve after extension of scalars. -/
def densityModularThreeHenselGenericIso (n : ℕ) :
    pullback densityThreeHenselGenericBase (densityModularThreeHenselStructure n) ≅
      pullback densityThreeHenselRationalBase (densityModularThreeGenericStructure n) :=
  pullbackRightPullbackFstIso densityThreeHenselBase (densityModularThreeStructure n)
      densityThreeHenselGenericBase ≪≫
    (eqToIso (congrArg (fun z ↦ pullback z (densityModularThreeStructure n))
      densityThreeHenselFractionBase_comp)) ≪≫
    (pullbackRightPullbackFstIso densityThreeGenericBase (densityModularThreeStructure n)
      densityThreeHenselRationalBase).symm

/-- The degree-nine coefficient field still factors through the ordinary Henselization. -/
abbrev densityThreeHenselNineBase : baseField TernaryNine ⟶ Spec (.of Rₕ) :=
  Spec.algebraMap (ZMod 3) TernaryNine ≫ densityThreeHenselF3Base

@[reassoc]
theorem densityThreeHenselNineBase_comp :
    densityThreeHenselNineBase ≫ densityThreeHenselBase = densityThreeNineBase := by
  rw [Category.assoc, densityThreeHenselF3Base_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The special curve over F₉ obtained from the Henselian model agrees with the actual modular
special fibre used for the Frobenius argument. -/
def densityModularThreeHenselNineIso (n : ℕ) :
    pullback densityThreeHenselNineBase (densityModularThreeHenselStructure n) ≅
      densityModularThreeNine n :=
  pullbackRightPullbackFstIso densityThreeHenselBase (densityModularThreeStructure n)
      densityThreeHenselNineBase ≪≫
    eqToIso (congrArg (fun z ↦ pullback z (densityModularThreeStructure n))
      densityThreeHenselNineBase_comp)

#print axioms densityThreeHenselFractionBase_comp
#print axioms densityModularThreeHenselGenericIso
#print axioms densityThreeHenselNineBase_comp
#print axioms densityModularThreeHenselNineIso

end
end GonalityDensity
