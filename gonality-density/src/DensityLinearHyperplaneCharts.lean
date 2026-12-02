import DensitySectionIdealCharts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Normalized affine equations of genuine projective linear hyperplanes
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial Proj HomogeneousLocalization

namespace GonalityDensity

universe u

noncomputable section

open Scheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type u} [CommRing K] [Fintype σ]

omit [Fintype σ] in
private theorem coordinate_isDegreeOne (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ K) ∈ MvPolynomial.homogeneousSubmodule σ K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

/-- The degree-one homogeneous form with coefficient vector `a`. -/
def polynomialLinearForm (a : σ → K) : MvPolynomial.homogeneousSubmodule σ K 1 :=
  ⟨∑ i, MvPolynomial.C (a i) * MvPolynomial.X i, Submodule.sum_mem _ fun i _ ↦
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C_mul_X (a i) i)⟩

omit [Fintype σ] in
private theorem polynomialTwistingOneInvertible :
    TauCeti.SheafOfModules.IsInvertible
      (R := (Proj (MvPolynomial.homogeneousSubmodule σ K)).ringCatSheaf)
      (twistingSheaf (MvPolynomial.homogeneousSubmodule σ K) (1 : ℤ)) :=
  isInvertible_twistingSheaf_of_iSup_eq_top (𝒜 := MvPolynomial.homogeneousSubmodule σ K)
    (MvPolynomial.X : σ → MvPolynomial σ K)
    coordinate_isDegreeOne
    (iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X σ K).le) 1

/-- The actual ideal sheaf cut out by a linear polynomial on polynomial
projective space. -/
def polynomialLinearHyperplaneIdeal (a : σ → K) :
    (Proj (MvPolynomial.homogeneousSubmodule σ K)).IdealSheafData :=
  homogeneousSectionZeroIdeal (MvPolynomial.homogeneousSubmodule σ K)
    (hL := polynomialTwistingOneInvertible (K := K) (σ := σ)) (polynomialLinearForm a)

/-- The normalized equation for the pullback of an actual projective linear
hyperplane on any affine open in the inverse image of `D₊(Xᵢ)`. Both the
constants and the coordinate ratios are transported by the actual ring map. -/
theorem polynomialLinearHyperplaneIdeal_comap_ideal_eq_span
    (a : σ → K) (i : σ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))
    (V : Y.affineOpens)
    (hV : V.val ≤ f ⁻¹ᵁ basicOpen (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X i)) :
    let W := basicOpen (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X i)
    let θ := ((f.appLE W V.val hV).hom).comp
      ((awayToSection (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X i)).hom)
    ((polynomialLinearHyperplaneIdeal a).comap f).ideal V =
      Ideal.span (Set.singleton (∑ j,
        θ (algebraMap K _ (a j)) * θ (TauCeti.MvPolynomial.awayXRatio (R := K) i j))) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let W := basicOpen 𝒜 (MvPolynomial.X i)
  let θ := ((f.appLE W V.val hV).hom).comp ((awayToSection 𝒜 (MvPolynomial.X i)).hom)
  have hq : ((polynomialLinearForm a : 𝒜 1) : MvPolynomial σ K).IsHomogeneous 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mp (polynomialLinearForm a).property
  have he := hq.aeval_awayXRatio i
  have hL : TauCeti.SheafOfModules.IsInvertible
      (R := (Proj 𝒜).ringCatSheaf) (twistingSheaf 𝒜 ((1 : ℕ) : ℤ)) :=
    polynomialTwistingOneInvertible (K := K) (σ := σ)
  change ((homogeneousSectionZeroIdeal 𝒜 (hL := hL) (polynomialLinearForm a)).comap f).ideal V = _
  refine (homogeneousSectionZeroIdeal_comap_ideal_eq_span 𝒜 (hL := hL) (polynomialLinearForm a)
    (coordinate_isDegreeOne i) f V hV).trans ?_
  apply congrArg (fun r : Γ(Y, V) ↦ Ideal.span (Set.singleton r))
  change θ (Away.mk 𝒜 (coordinate_isDegreeOne i) 1
    (polynomialLinearForm a : MvPolynomial σ K) _) = _
  rw [← he]
  simp [polynomialLinearForm, map_sum, map_mul, θ, W, 𝒜]

end

end GonalityDensity

#print axioms GonalityDensity.polynomialLinearHyperplaneIdeal_comap_ideal_eq_span
