import DensityModularArithmeticTheorem15
import DensityModularDivisorVariation

/-! # Special divisor families from an immersed abelian parameter -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

set_option backward.isDefEq.respectTransparency false in
/-- A positive-dimensional abelian variety embedded in the special
divisor scheme gives the varying projective family over `F₉`. -/
theorem hasVaryingSpecialDivisorFamily_of_closed_divisor_immersion
    (n d : ℕ) {H : Over (Spec (.of modularThreeDVR))}
    (hH : IsProper H.hom)
    (r : (relativeEffectiveCartierDegreeSubfunctor
      (densityModularThreeStructure n) d).toFunctor.RepresentableBy H)
    (B : AbelianVariety TernaryNine) (hDim : 0 < B.dim)
    (w : B.toOver ⟶ (Over.pullback densityThreeNineBase).obj H)
    (hClosed : IsClosedImmersion w.left) : HasVaryingSpecialDivisorFamily n d := by
  let H₉ := (Over.pullback densityThreeNineBase).obj H
  have : IsProper H₉.hom := MorphismProperty.of_isPullback
    (P := @IsProper) (IsPullback.of_hasPullback H.hom densityThreeNineBase) hH
  let r₉ := relativeDivisorBaseChangeRepresentableBy
    (densityModularThreeStructure n) densityThreeNineBase r
  let : H₉.left.Over (baseField TernaryNine) := ⟨H₉.hom⟩
  let : B.toScheme.Over (baseField TernaryNine) := ⟨B.toOver.hom⟩
  have : H₉.left.IsProjectiveOver TernaryNine :=
    densityModularThreeNine_isProjective_degreeDivisor n d r₉
  have : w.left.IsOver (baseField TernaryNine) := ⟨Over.w w⟩
  have : B.toScheme.IsProjectiveOver TernaryNine :=
    Scheme.IsProjectiveOver.of_isClosedImmersion TernaryNine w.left
  exact hasVaryingSpecialDivisorFamily_of_mono_divisor n d B hDim inferInstance r₉ w

#print axioms hasVaryingSpecialDivisorFamily_of_closed_divisor_immersion

end
end NajmanSupersingular.YOneModel
