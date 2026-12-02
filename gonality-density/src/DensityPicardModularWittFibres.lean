import DensityPicardActualModularThree
import TauCeti.RingTheory.WittVector.PadicInt
import TauCeti.RingTheory.Localization.Defs
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Generic and special fibres of the modular Witt family

The algebraically closed residue fibre is the geometric base change
of the nine-element model in the Frobenius agreement argument.
Characteristic-zero field fibres are base changes of the actual
rational generic fibre of the arithmetic model.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "R" => modularThreeDVR
local notation "W" => geometricWittDVR 3
local notation "S" => Spec (CommRingCat.of (geometricWittDVR 3))

/-- The Witt coefficient map out of the arithmetic DVR is injective. -/
theorem modularThreeToGeometricWitt_injective :
    Function.Injective modularThreeToGeometricWitt := by
  unfold modularThreeToGeometricWitt
  exact IsLocalization.lift_injective_of_injective _
    (show Function.Injective (Int.castRingHom W) from Int.cast_injective)

/-- The Witt coefficient map is faithfully flat on spectra. -/
theorem densityThreeWittBase_flat_surjective :
    Flat densityThreeWittBase ∧ Surjective densityThreeWittBase := by
  let : Algebra R W := modularThreeToGeometricWitt.toAlgebra
  have hinj : Function.Injective (algebraMap R W) := modularThreeToGeometricWitt_injective
  have : Module.IsTorsionFree R W := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r w hrw
    rw [Algebra.smul_def, mul_eq_zero] at hrw
    exact hrw.imp (fun h ↦ hinj (h.trans (map_zero _).symm)) id
  have : IsBezout R := inferInstance
  have : Module.Flat R W := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  let e : W →+* TernaryGeom := WittVector.constantCoeff
  have hres : e.comp (algebraMap R W) =
      (algebraMap (ZMod 3) TernaryGeom).comp modularThreeResidueMap :=
    IsLocalization.ringHom_ext modularThreePrime.asIdeal.primeCompl (Subsingleton.elim _ _)
  have : IsLocalHom modularThreeResidueMap := modularThreeResidueMap_surjective.isLocalHom _
  have : IsLocalHom (e.comp (algebraMap R W)) := by
    rw [hres]
    infer_instance
  have : IsLocalHom (algebraMap R W) := isLocalHom_of_comp (algebraMap R W) e
  have : Module.FaithfullyFlat R W := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨inferInstanceAs (Flat (Spec.algebraMap R W)),
    inferInstanceAs (Surjective (Spec.algebraMap R W))⟩

/-- The geometric residue-field point of the Witt DVR. -/
abbrev densityThreeWittSpecialBase : baseField TernaryGeom ⟶ S :=
  Spec.map (CommRingCat.ofHom (WittVector.constantCoeff : W →+* TernaryGeom))

set_option backward.isDefEq.respectTransparency false in
/-- The two paths to the original arithmetic base give the same
geometric point above three. -/
theorem densityThreeWittSpecialBase_comp :
    densityThreeWittSpecialBase ≫ densityThreeWittBase = ternaryBaseChange ≫ densityThreeNineBase := by
  change (Spec.map _ ≫ Spec.map _) = (Spec.map _ ≫ Spec.map _)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext modularThreePrime.asIdeal.primeCompl
  exact Subsingleton.elim _ _

/-- The geometric Witt fibre is canonically the curve used by the
Frobenius and diamond comparisons over the nine-element field. -/
def densityModularWittSpecialIso (k : ℕ) :
    pullback densityThreeWittSpecialBase (densityModularWittStructure k) ≅
      pullback (densityModularThreeNineStructure k) ternaryBaseChange :=
  pullbackRightPullbackFstIso densityThreeWittBase (densityModularThreeStructure k) densityThreeWittSpecialBase ≪≫
    pullback.congrHom densityThreeWittSpecialBase_comp rfl ≪≫
    (pullbackRightPullbackFstIso densityThreeNineBase (densityModularThreeStructure k) ternaryBaseChange).symm ≪≫
    pullbackSymmetry _ _

@[reassoc]
theorem densityModularWittSpecialIso_comp (k : ℕ) :
    (densityModularWittSpecialIso k).hom ≫
        pullback.snd (densityModularThreeNineStructure k) ternaryBaseChange =
      pullback.fst densityThreeWittSpecialBase (densityModularWittStructure k) := by
  simp [densityModularWittSpecialIso, pullback.congrHom]

section Generic

variable (K : Type) [Field K] [CharZero K] [Algebra W K]

set_option backward.isDefEq.respectTransparency false in
/-- The two maps from a characteristic-zero Witt test field to the
arithmetic base agree. -/
theorem densityThreeWittGenericBase_comp :
    Spec.algebraMap W K ≫ densityThreeWittBase =
      Spec.algebraMap ℚ K ≫ densityThreeGenericBase := by
  change (Spec.map _ ≫ Spec.map _) = (Spec.map _ ≫ Spec.map _)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext modularThreePrime.asIdeal.primeCompl
  exact Subsingleton.elim _ _

/-- A characteristic-zero field fibre of the Witt model is the base
change of the actual rational generic modular curve. -/
def densityModularWittGenericIso (k : ℕ) :
    pullback (Spec.algebraMap W K) (densityModularWittStructure k) ≅
      pullback (Spec.algebraMap ℚ K) (densityModularThreeGenericStructure k) :=
  pullbackRightPullbackFstIso densityThreeWittBase (densityModularThreeStructure k) (Spec.algebraMap W K) ≪≫
    pullback.congrHom (densityThreeWittGenericBase_comp K) rfl ≪≫
    (pullbackRightPullbackFstIso densityThreeGenericBase (densityModularThreeStructure k)
      (Spec.algebraMap ℚ K)).symm

@[reassoc]
theorem densityModularWittGenericIso_comp (k : ℕ) :
    (densityModularWittGenericIso K k).hom ≫
        pullback.fst (Spec.algebraMap ℚ K) (densityModularThreeGenericStructure k) =
      pullback.fst (Spec.algebraMap W K) (densityModularWittStructure k) := by
  simp [densityModularWittGenericIso, pullback.congrHom]

end Generic

/-- The actual generic point of the Witt DVR fits the generic fibre
comparison with the arithmetic rational curve. -/
abbrev densityModularWittFractionIso (k : ℕ) := densityModularWittGenericIso (FractionRing W) k

#print axioms densityThreeWittSpecialBase_comp
#print axioms modularThreeToGeometricWitt_injective
#print axioms densityThreeWittBase_flat_surjective
#print axioms densityModularWittSpecialIso_comp
#print axioms densityThreeWittGenericBase_comp
#print axioms densityModularWittGenericIso_comp
#print axioms densityModularWittFractionIso

end
end GonalityDensity
