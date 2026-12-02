import Theorem12OpenSpecializationTransport
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-! # Gonality specialization along a local map of DVRs -/

open IsLocalRing IsDedekindDomain.HeightOneSpectrum TauCeti

namespace Theorem12.OpenSpecialization

noncomputable section

variable {R S K F : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] [Algebra R S]
  [IsLocalHom (algebraMap R S)] [Field K] [Field F] [Algebra R K] [Algebra S F]
  [Algebra K F] [Algebra R F] [IsScalarTower R K F] [IsScalarTower R S F]
  [IsFractionRing R K] [IsFractionRing S F]

local notation "vK" => valuation K (IsDiscreteValuationRing.maximalIdeal R)
local notation "vF" => valuation F (IsDiscreteValuationRing.maximalIdeal S)
local notation "A" => Valuation.valuationSubring vK
local notation "B" => Valuation.valuationSubring vF

private theorem fractionValuation_extension : Valuation.HasExtension vK vF where
  val_isEquiv_comap := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro x
    change vK x ≤ 1 ↔ vF (algebraMap K F x) ≤ 1
    have hcomp : (algebraMap S F).comp (algebraMap R S) =
        (algebraMap K F).comp (algebraMap R K) :=
      (IsScalarTower.algebraMap_eq R S F).symm.trans (IsScalarTower.algebraMap_eq R K F)
    constructor
    · intro hx
      obtain ⟨r, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
      rw [← RingHom.comp_apply, ← hcomp, RingHom.comp_apply]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    · intro hx
      obtain ⟨r, rfl⟩ := TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap
        (IsFractionRing.injective S F) hcomp (IsDiscreteValuationRing.exists_lift_of_le_one hx)
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _

/-- A local map of DVRs carrying a base element to a uniformizer specializes gonality from
the fraction field to the residue field, provided the residue function field has exact constants.
It applies to the stalk at the generic point of a reduced special component of an open model. -/
theorem gonality_residue_le_of_localDVR (π : R) (hπ : Irreducible (algebraMap R S π))
    (hF : IsFunctionField K F) (hL : IsFunctionField (ResidueField R) (ResidueField S))
    (hex : IsIntegrallyClosedIn (ResidueField R) (ResidueField S)) :
    gonality (ResidueField R) (ResidueField S) ≤ gonality K F := by
  have : Valuation.HasExtension vK vF := fractionValuation_extension
  let eR : R ≃+* A := IsDiscreteValuationRing.equivValuationSubring
  let eS : S ≃+* B := IsDiscreteValuationRing.equivValuationSubring
  have he (r : R) : algebraMap A B (eR r) = eS (algebraMap R S r) := by
    apply Subtype.ext
    change algebraMap K F (algebraMap R K r) = algebraMap S F (algebraMap R S r)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hB : IsDiscreteValuationRing B := inferInstance
  have hπ' : Irreducible (algebraMap A B (eR π)) := by
    rw [he]
    exact hπ.map eS.toMulEquiv
  let e₁ := ResidueField.mapEquiv eR
  let e₂ := ResidueField.mapEquiv eS
  have he' : e₂.toRingHom.comp (algebraMap (ResidueField R) (ResidueField S)) =
      (algebraMap (ResidueField A) (ResidueField B)).comp e₁.toRingHom := by
    ext t : 1
    obtain ⟨r, rfl⟩ := residue_surjective (R := R) t
    change e₂ (algebraMap (ResidueField R) (ResidueField S) (residue R r)) =
      algebraMap (ResidueField A) (ResidueField B) (e₁ (residue R r))
    rw [ResidueField.algebraMap_residue]
    change residue B (eS (algebraMap R S r)) =
      algebraMap (ResidueField A) (ResidueField B) (residue A (eR r))
    rw [ResidueField.algebraMap_residue, he]
  have hgon := gonality_eq_of_equiv_equiv e₁ e₂ he'
  have hL' : IsFunctionField (ResidueField A) (ResidueField B) :=
    gonality_pos_iff.mp (hgon ▸ gonality_pos hL)
  rw [hgon]
  exact gonality_residue_le vK vF (eR π) hπ' hF hL'
    (hex.of_ringEquiv e₁ e₂ (fun r ↦ DFunLike.congr_fun he' r))

#print axioms gonality_residue_le_of_localDVR

end

end Theorem12.OpenSpecialization
