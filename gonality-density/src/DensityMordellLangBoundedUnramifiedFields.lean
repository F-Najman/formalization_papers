import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.FieldTheory.Normal.Closure

/-! # Common finite Galois fields from bounded unramifiedness -/

namespace GonalityDensity

open IsDedekindDomain NumberField
open scoped NumberField

noncomputable section

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

/-- A fixed degree bound and a fixed finite ramification set give one finite Galois
extension containing all the fields satisfying those restrictions. -/
theorem exists_common_galois_field_of_bounded_unramifiedness
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) (n : ℕ) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ F : IntermediateField K Ω, FiniteDimensional K F → Module.finrank K F ≤ n →
        (∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal) → F ≤ L := by
  let T : Set (IntermediateField K Ω) :=
    {F | FiniteDimensional K F ∧ Module.finrank K F ≤ n ∧
      ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal}
  let M : IntermediateField K Ω := ⨆ F : T, F.val
  have hT : Finite T :=
    (TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le (Ω := Ω) S hS n).to_subtype
  have hF (F : T) : FiniteDimensional K F.val := F.property.1
  have hM : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_iSup_of_finite (t := fun F : T ↦ F.val)
  let L := IntermediateField.normalClosure K M Ω
  have hL : FiniteDimensional K L := inferInstance
  have hGal : IsGalois K L := IsGalois.mk
  refine ⟨L, hL, hGal, fun F hFin hn hRam ↦ ?_⟩
  have hFM : F ≤ M := le_iSup (fun F : T ↦ F.val) (⟨F, hFin, hn, hRam⟩ : T)
  exact hFM.trans (IntermediateField.le_normalClosure _)

#print axioms exists_common_galois_field_of_bounded_unramifiedness

end
end GonalityDensity
