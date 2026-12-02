import Mathlib.RingTheory.Localization.Free

/-! # Spreading an affine module basis using a denominator from the base -/

namespace GonalityDensity

noncomputable section

variable {R B B' M M' : Type*} [CommRing R] [CommRing B] [CommRing B']
  [Algebra R B] [Algebra B B'] [AddCommGroup M] [AddCommGroup M']
  [Module B M] [Module B M'] [Module B' M'] [IsScalarTower B B' M']
  [Module.FinitePresentation B M] (S : Submonoid R)
  [IsLocalization (S.map (algebraMap R B)) B']
  (f : M →ₗ[B] M') [IsLocalizedModule (S.map (algebraMap R B)) f]

include f in
/-- A finite basis after localizing in a set of scalar denominators from the base already exists
when one inverts a single scalar from that base. -/
theorem exists_basis_localizedModule_away_fromBase {I : Type*} [Finite I]
    (b : Module.Basis I B' M') :
    ∃ r ∈ S, Nonempty (Module.Basis I (Localization.Away (algebraMap R B r))
      (LocalizedModule.Away (algebraMap R B r) M)) := by
  obtain ⟨r, hr, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    (S.map (algebraMap R B)) f B' b
  obtain ⟨r, hr, rfl⟩ := hr
  exact ⟨r, hr, ⟨b'⟩⟩

#print axioms exists_basis_localizedModule_away_fromBase

end
end GonalityDensity
