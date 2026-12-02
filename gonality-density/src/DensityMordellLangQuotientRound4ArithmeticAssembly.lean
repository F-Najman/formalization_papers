import DensityMordellLangQuotientRound4ModelToQuotient
import DensityMordellLangQuotientRound4GeometricKernel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Abelian-subvariety quotients over fields of characteristic zero
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

set_option maxHeartbeats 650000 in
/-- The geometric abelian quotient descends through a finite algebraic
extension to the ordinary abelian quotient over the ground field. -/
theorem abelianSubvarietySchemeQuotients_of_algebraicClosure
    (k Ω : Type u) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] : AbelianSubvarietySchemeQuotients k := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  intro J C i hi hCI
  obtain ⟨P, q, hProper, hFlat, hSurj, hLFP, hK⟩ :=
    exists_fppf_geometricKernelPair_quotient (L := Ω) i
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (TauCeti.IntermediateField.FiniteSubextension k Ω)ᵒᵖ)
  have hJqc : QuasiCompact J.toOver.hom := inferInstance
  have hJqs : QuasiSeparated J.toOver.hom := inferInstance
  have hPfp : LocallyOfFinitePresentation P.hom := inferInstance
  have hPqc : QuasiCompact P.hom := inferInstance
  have hPqs : QuasiSeparated P.hom := inferInstance
  have hModels := @nonempty_fieldStageModel k Ω _ _ _ _ i₀
    J.toOver hJqc hJqs P hPfp hPqc hPqs q
  exact hModels.elim fun M ↦
    @exists_abelianSubvarietySchemeQuotient_of_fieldStageModel k Ω _ _ _ _
      J C i hi hCI P q M hFlat hSurj hLFP hK

/-- The ordinary quotient by a closed abelian subvariety exists over every
characteristic-zero field, including the scheme-theoretic identity fibre. -/
theorem abelianSubvarietySchemeQuotients_of_charZero {k : Type u} [Field k] [CharZero k] :
    AbelianSubvarietySchemeQuotients k :=
  abelianSubvarietySchemeQuotients_of_algebraicClosure k (AlgebraicClosure k)

/-- Ordinary abelian-subvariety quotients over the rational numbers. -/
theorem rational_abelianSubvarietySchemeQuotients : AbelianSubvarietySchemeQuotients ℚ :=
  abelianSubvarietySchemeQuotients_of_charZero

#print axioms abelianSubvarietySchemeQuotients_of_algebraicClosure
#print axioms abelianSubvarietySchemeQuotients_of_charZero
#print axioms rational_abelianSubvarietySchemeQuotients

end GonalityDensity
