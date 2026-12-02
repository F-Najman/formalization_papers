import DensityRegularLocalFactorial
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Chart
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineComplement
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! # Cartier boundaries and finite flat affine-space charts for abelian projectivity -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k]

/-- The proper structure morphism of an abelian variety gives an absolutely closed diagonal. -/
theorem isClosedImmersion_diagonal_abelianVariety (A : AbelianVariety k) :
    IsClosedImmersion (pullback.diagonal (terminal.from A.toScheme)) := by
  have hSep : IsSeparated (terminal.from A.toScheme) := by
    rw [show terminal.from A.toScheme = A.toOver.hom ≫ terminal.from (Spec (.of k))
      from Subsingleton.elim _ _]
    infer_instance
  exact hSep.isClosedImmersion_diagonal

/-- The complement of every nonempty affine open of a native abelian variety has its actual
vanishing ideal an effective Cartier divisor. -/
theorem affineComplement_isEffectiveCartier_abelianVariety (A : AbelianVariety k)
    {U : A.toScheme.Opens} (hU : IsAffineOpen U) (hne : (U : Set A.toScheme).Nonempty) :
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨(U : Set A.toScheme)ᶜ, U.isOpen.isClosed_compl⟩).IsEffectiveCartier := by
  have : IsClosedImmersion (pullback.diagonal (terminal.from A.toScheme)) :=
    isClosedImmersion_diagonal_abelianVariety A
  apply A.toScheme.isEffectiveCartier_vanishingIdeal_compl_of_isAffineOpen hU (U.isOpen.dense hne)
  intro x _
  have := isRegularLocalRing_stalk_of_smooth A.toOver.hom x
  exact uniqueFactorizationMonoid_of_regularLocalRing _

/-- A finite flat parameter chart for a native abelian variety, with a principal open
in polynomial affine space as its parameter scheme. -/
structure AbelianFiniteFlatParameter (A : AbelianVariety k) where
  dimension : ℕ
  denominator : MvPolynomial (Fin dimension) k
  denominator_ne_zero : denominator ≠ 0
  chart : Scheme.{u}
  immersion : chart ⟶ A.toScheme
  isOpenImmersion_immersion : IsOpenImmersion immersion
  affine : IsAffine chart
  nonempty : Nonempty chart
  parameterMap : chart ⟶ Spec (.of (Localization.Away denominator))
  parameterMap_finite : IsFinite parameterMap
  parameterMap_flat : Flat parameterMap
  parameterMap_surjective : Surjective parameterMap
  parameterMap_finitePresentation : LocallyOfFinitePresentation parameterMap
  commutes : immersion ≫ A.toOver.hom =
    parameterMap ≫ Spec.algebraMap k (Localization.Away denominator)

/-- Noether normalization and generic freeness give a finite flat parameter chart on
the actual underlying scheme of an abelian variety. -/
theorem nonempty_abelianFiniteFlatParameter (A : AbelianVariety k) :
    Nonempty (AbelianFiniteFlatParameter A) := by
  obtain ⟨W, j, d, r, π, hj, hW, hne, hr, hfin, hflat, hsurj, hfp, hOver⟩ :=
    A.toOver.hom.exists_isOpenImmersion_isFinite_flat_surjective_localizationAway_mvPolynomial
  exact ⟨⟨d, r, hr, W, j, hj, hW, hne, π, hfin, hflat, hsurj, hfp, hOver⟩⟩

#print axioms affineComplement_isEffectiveCartier_abelianVariety
#print axioms nonempty_abelianFiniteFlatParameter

end
end GonalityDensity
