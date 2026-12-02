import DensityMordellLangProductNormalizationEvaluations

namespace GonalityDensity

universe u v
open Height MvPolynomial

/-- Raising only the universe of a literal numerator index preserves its
support-indexed projective coefficient height. -/
theorem literalFrameULift_coeff_height
    {k : Type u} [Field k] [NumberField k] {α : Type u}
    {I : Type v} [Finite I] (A : I → MvPolynomial α k) :
    Height.logHeight (fun q : Σ f : ULift.{u} I, (A f.down).support => (A q.1.down).coeff q.2) =
      Height.logHeight (fun q : Σ f : I, (A f).support => (A q.1).coeff q.2) := by
  classical
  let e : (Σ f : ULift.{u} I, (A f.down).support) ≃ (Σ f : I, (A f).support) :=
    ⟨fun f => ⟨f.1.down,f.2⟩,fun f => ⟨⟨f.1⟩,f.2⟩,fun _ => rfl,fun _ => rfl⟩
  change Height.logHeight ((fun q : Σ f : I, (A f).support => (A q.1).coeff q.2) ∘ e) = _
  rw [Height.logHeight_comp_equiv]

#print axioms literalFrameULift_coeff_height

end GonalityDensity
