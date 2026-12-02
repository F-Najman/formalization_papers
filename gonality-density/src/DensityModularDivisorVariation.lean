import DensitySliceProjective
import DensityModularAbelContradiction

/-! # Variation from the represented divisor scheme -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace NajmanSupersingular.YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance (n : ℕ) : IsProper (densityModularThreeNineStructure n) := (densityModularThreeNineStructure_good n).2.1
local instance (n : ℕ) : RelativeDimensionLE 1 (densityModularThreeNineStructure n) := by
  have := (densityModularThreeNineStructure_good n).1
  exact relativeDimensionLE_of_smoothOfRelativeDimension 1 _

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A monomorphism into the represented degree-divisor scheme supplies the varying divisors
for the numerical argument, without requiring a Picard representative over the residue field. -/
theorem hasVaryingSpecialDivisorFamily_of_mono_divisor
    (n d : ℕ) (A : AbelianVariety TernaryNine) (hDim : 0 < A.dim)
    (hProj : letI : A.toScheme.Over (baseField TernaryNine) := ⟨A.toOver.hom⟩
      A.toScheme.IsProjectiveOver TernaryNine)
    {H : Over (baseField TernaryNine)}
    (r : (relativeEffectiveCartierDegreeSubfunctor
      (densityModularThreeNineStructure n) d).toFunctor.RepresentableBy H)
    (w : Over.mk A.toOver.hom ⟶ H) [Mono w.left] :
    HasVaryingSpecialDivisorFamily n d := by
  let c := densityModularThreeNineStructure n
  let D := r.homEquiv w
  obtain ⟨m, hSmooth⟩ := exists_smoothOfRelativeDimension_succ_of_abelian_dim_pos A hDim
  have hdim : topologicalKrullDim A.toScheme = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension A.toOver.hom
  have : Nontrivial A.toScheme := not_subsingleton_iff_nontrivial.mp fun hSub ↦ by
    have hZero : topologicalKrullDim A.toScheme = 0 :=
      topologicalKrullDim_eq_zero_iff_subsingleton.mpr hSub
    rw [hdim] at hZero
    have hpos : (0 : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.succ_pos m
    exact hpos.ne' hZero
  let : (densityModularThreeNine n).Over (baseField TernaryNine) := ⟨c⟩
  have hMono : Mono w := Over.mono_of_mono_left w
  have hInj : Function.Injective
      (geometricCartierFibre (C := densityModularThreeNine n) A.toOver.hom D.val.val) := by
    intro y z hz
    have heq : (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.map y.op D =
        (relativeEffectiveCartierDegreeSubfunctor c d).toFunctor.map z.op D :=
      Subtype.ext (Subtype.ext hz)
    apply (cancel_mono w).mp
    apply r.homEquiv.injective
    rw [r.homEquiv_comp, r.homEquiv_comp]
    exact heq
  have hInf := infinite_geometric_parameter_points A.toOver.hom
  let : A.toScheme.Over (baseField TernaryNine) := ⟨A.toOver.hom⟩
  have : A.toScheme.IsProjectiveOver TernaryNine := hProj
  obtain ⟨σ, hσ, j, hj⟩ :=
    exists_polynomialProjectiveEmbedding (R := TernaryNine) (X := A.toScheme)
  exact ⟨A, m, hSmooth, D, Set.infinite_range_of_injective hInj, σ, hσ, j.left, hj, Over.w j⟩

#print axioms hasVaryingSpecialDivisorFamily_of_mono_divisor

end
end NajmanSupersingular.YOneModel
