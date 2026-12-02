import DensityMordellLangUniversalProjectionOpens
import TauCeti.RingTheory.KrullDimension.Integral

namespace GonalityDensity

/-- Under a finite map to a polynomial normalization, every component of
the full dimension dominates the parameter space. -/
theorem finite_parameter_projection_injective_on_full_dimension
    {k A : Type*} [Field k] [CommRing A] {n : ℕ}
    (f : MvPolynomial (Fin n) k →+* A) (hf : f.Finite) (p : Ideal A)
    (hd : ringKrullDim (A ⧸ p) = n) :
    Function.Injective ((Ideal.Quotient.mk p).comp f) := by
  let R := MvPolynomial (Fin n) k
  let g := (Ideal.Quotient.mk p).comp f
  have hdf : ringKrullDim R = n := by
    dsimp [R]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  letI : FiniteRingKrullDim R := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hdf
  have hfin : g.Finite := (RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective)).comp hf
  exact RingHom.injective_of_isIntegral_of_ringKrullDim_le g hfin.to_isIntegral (by rw [hdf,hd])

end GonalityDensity

#print axioms GonalityDensity.finite_parameter_projection_injective_on_full_dimension
