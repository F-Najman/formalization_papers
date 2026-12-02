import DensityMordellLangProjectiveZeroLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-! # Geometric basepoint-freeness of homogeneous equations -/

open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι : Type u}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PGrad" => MvPolynomial.homogeneousSubmodule ι k
local notation "PProj" => Proj PGrad

private instance polynomialProjectiveTwisting_isInvertible (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible PProj (Proj.twistingSheaf PGrad n) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top X
    (fun i ↦ (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i))
    (Proj.iSup_basicOpen_eq_top PGrad (X : ι → MvPolynomial ι k)
      (irrelevant_eq_span_X ι k).le) n

set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous forms whose restricted nonvanishing loci cover a subscheme have no common
nonzero zero on its affine cone over any extension field. -/
theorem noBasepoint_polynomial_vanishingIdeal_of_cover
    {Y : Scheme.{u}} (f : Y ⟶ PProj) [IsClosedImmersion f]
    {m : ℕ} (hm : 0 < m) {τ : Type*} (p : τ → PGrad m)
    (hCover : ∀ y : Y, ∃ j, f y ∈ Proj.basicOpen PGrad (p j).val)
    (a : ι → L) (ha : a ∈ MvPolynomial.zeroLocus L
      (ProjectiveSpectrum.vanishingIdeal (Set.range f)).toIdeal)
    (hZero : ∀ j, MvPolynomial.aeval a (p j).val = 0) : a = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := (mem_polynomial_vanishingIdeal_iff f.isClosedEmbedding.isClosed_range a hne).mp ha
  obtain ⟨j, hj⟩ := hCover y
  have hs := (polynomialProjectivePointOver_mem_basicOpen_iff a hne hm (p j).property).mp
    (hy ▸ hj)
  exact hs (hZero j)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical restricted global sections provide precisely the cover used to certify that
the homogeneous forms have no common projective zero. -/
theorem noBasepoint_polynomial_vanishingIdeal_of_restricted_nonvanishingLocus
    {Y : Scheme.{u}} (f : Y ⟶ PProj) [IsClosedImmersion f]
    {m : ℕ} (hm : 0 < m) {τ : Type*} (p : τ → PGrad m)
    (hCover : ∀ y : Y, ∃ j, y ∈ ((pullback f).obj (Proj.twistingSheaf PGrad m)).nonvanishingLocus
      (f.pullbackSections (Proj.twistingSheaf PGrad m) ⊤
        (Proj.toTwistingSheaf PGrad (rfl : (m : ℤ) = m) ⊤ (p j))))
    (a : ι → L) (ha : a ∈ MvPolynomial.zeroLocus L
      (ProjectiveSpectrum.vanishingIdeal (Set.range f)).toIdeal)
    (hZero : ∀ j, MvPolynomial.aeval a (p j).val = 0) : a = 0 := by
  have hx (i : ι) : (X i : MvPolynomial ι k) ∈ PGrad 1 :=
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)
  have hTop := Proj.iSup_basicOpen_eq_top PGrad (X : ι → MvPolynomial ι k)
    (irrelevant_eq_span_X ι k).le
  have := Proj.isInvertible_twistingSheaf_of_iSup_eq_top X hx hTop (m : ℤ)
  apply noBasepoint_polynomial_vanishingIdeal_of_cover f hm p _ a ha hZero
  intro y
  obtain ⟨j, hj⟩ := hCover y
  rw [Scheme.Hom.nonvanishingLocus_pullbackSections,
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf X hx hTop] at hj
  exact ⟨j, hj⟩

#print axioms noBasepoint_polynomial_vanishingIdeal_of_cover
#print axioms noBasepoint_polynomial_vanishingIdeal_of_restricted_nonvanishingLocus

end
end GonalityDensity
