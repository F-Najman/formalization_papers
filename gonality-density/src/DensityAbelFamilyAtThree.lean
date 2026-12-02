import DensityAbelHorizontalCartier
import DensityDescendedAbelianWitness
import DensityPolarizationDescent
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding

/-! # The degree-nine agreement bound for an actual finite-flat Abel family -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme

namespace GonalityDensity

universe u v

noncomputable section

set_option maxHeartbeats 1300000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K σ : Type u} [Field k] [Finite k]
  [Field K] [Algebra k K] [IsAlgClosed K] [IsGalois k K]
  [Fintype σ] [DecidableEq σ]
  {C₀ : Scheme.{u}} [C₀.Over (Spec (.of k))] [C₀.IsCurveOver k]
  [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))]
  [GeometricallyIntegral (C₀ ↘ Spec (.of k))]
  (A₀ : AbelianVariety k)

local notation "g" => Spec.algebraMap k K
local notation "c₀" => (C₀ ↘ Spec (CommRingCat.of k))
local notation "a₀" => A₀.toOver.hom
local notation "C" => (pullback c₀ g : Scheme)
local notation "c" => pullback.snd c₀ g
local notation "G" => (pullback a₀ g : Scheme)
local notation "b₀" => pullback.snd a₀ g
local notation "Prod" => (pullback c b₀ : Scheme)

local instance abelFamilyGroundDVR :
    ∀ z : CodimensionOnePoint C₀, IsDiscreteValuationRing (C₀.presheaf.stalk (z : C₀)) := fun z ↦ by
  have : Smooth c₀ := SmoothOfRelativeDimension.smooth 1 c₀
  have : IsRegular C₀ := IsRegular.of_smooth c₀
  have : IsLocallyNoetherian C₀ := LocallyOfFiniteType.isLocallyNoetherian c₀
  exact IsNormalScheme.isDiscreteValuationRing_stalk z.val z.property

local instance abelFamilyCurveRelativeDimension : RelativeDimensionLE 1 c₀ :=
  relativeDimensionLE_of_smoothOfRelativeDimension 1 c₀

local instance abelFamilyCurveOver : (C).Over (Spec (.of K)) := ⟨c⟩

set_option backward.isDefEq.respectTransparency false in
/-- A horizontal finite-flat divisor family gives the Section 4 agreement bound over a finite field. The divisor, descended polarization and common smooth slice are
constructed from the supplied family and the parameter's projective embedding. -/
theorem agreement_count_over_finiteField_of_surjective_divisorFamily
    {ι : Type v} (S : Finset ι) (m d : ℕ)
    [SmoothOfRelativeDimension (m + 1) a₀]
    (D : (relativeEffectiveCartierDegreeSubfunctor c₀ d).toFunctor.obj (op (Over.mk a₀)))
    (hDom : Function.Surjective (D.val.val.subschemeι ≫ pullback.snd a₀ c₀))
    (e₀ : A₀.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion e₀]
    (he₀ : e₀ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = a₀)
    (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r] (e : ℕ)
    (he : Nat.card k = r ^ e) (hCard : 0 < Nat.card k)
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    (S.card : ℝ) ≤ (Real.sqrt (Nat.card k) + 1)^2 * (d : ℝ) := by
  have hf : SmoothOfRelativeDimension 1 c := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd c₀ g))
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := inferInstanceAs (GeometricallyIntegral (pullback.snd c₀ g))
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : IsRegular C := IsRegular.of_smooth c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd c₀ g))
  have : (C).IsCurveOver K := ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension c⟩
  have : ∀ z : CodimensionOnePoint C, IsDiscreteValuationRing ((C).presheaf.stalk (z : C)) :=
    fun z ↦ IsNormalScheme.isDiscreteValuationRing_stalk z.val z.property
  have : Scheme.IsProjectiveOver K (X := C) := Scheme.isProjectiveOver_of_isCurveOver C
  obtain ⟨j, hj, hjK, J, hJ, hL⟩ := exists_descended_cartier_polynomial_polarization
    (K := K) a₀ e₀ he₀
  obtain ⟨I₀, hI, hInt, hFin, hSurjQ, hSurjP, hRank, hHoriz⟩ :=
    exists_bounded_descended_horizontal_cartier_of_surjective_divisorFamily (K := K) a₀ d D hDom
  obtain ⟨w⟩ := exists_densityIntersectionAtFiniteField_of_descended_cartier c₀ A₀ S m d
    j hjK hJ hL r e he hCard hI (hRank _) hHoriz hSurjP.1 x₀ hx₀ x hx hDistinct τ hτ hAgree
  exact w.agreement_count_le hCard

/-- The finite-field agreement bound gives the factor sixteen over nine elements. -/
theorem agreement_count_at_three_of_surjective_divisorFamily
    {ι : Type v} (S : Finset ι) (m d : ℕ)
    [SmoothOfRelativeDimension (m + 1) a₀]
    (D : (relativeEffectiveCartierDegreeSubfunctor c₀ d).toFunctor.obj (op (Over.mk a₀)))
    (hDom : Function.Surjective (D.val.val.subschemeι ≫ pullback.snd a₀ c₀))
    (e₀ : A₀.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion e₀]
    (he₀ : e₀ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = a₀)
    (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r] (e : ℕ)
    (he : Nat.card k = r ^ e) (hNine : Nat.card k = 9)
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    S.card ≤ 16 * d := by
  have h := agreement_count_over_finiteField_of_surjective_divisorFamily A₀ S m d D hDom e₀ he₀
    r e he (by omega) x₀ hx₀ x hx hDistinct τ hτ hAgree
  have hSqrt : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hNine] at h
  norm_num [hSqrt] at h
  exact_mod_cast h

set_option backward.isDefEq.respectTransparency false in
/-- The finite-flat Abel family gives the Section 4 agreement bound at
`q = 9`. The divisor, descended polarization and common smooth slice are
constructed from the supplied family and the parameter's projective embedding. -/
theorem agreement_count_at_three_of_mono_abelClass
    [HasPicardScheme c₀] {ι : Type v} (S : Finset ι) (m d : ℕ)
    [SmoothOfRelativeDimension (m + 1) a₀]
    (D : (relativeEffectiveCartierDegreeSubfunctor c₀ d).toFunctor.obj (op (Over.mk a₀)))
    (b : Over.mk a₀ ⟶ picardScheme c₀) [Mono b]
    (hb : effectiveDivisorPicardClass c₀ D = (picardSchemeRepresentableBy c₀).homEquiv b)
    (e₀ : A₀.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion e₀]
    (he₀ : e₀ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = a₀)
    (r : ℕ) [Fact r.Prime] [CharP k r] [CharP K r] (e : ℕ)
    (he : Nat.card k = r ^ e) (hNine : Nat.card k = 9)
    (x₀ : Spec (.of K) ⟶ C) (hx₀ : x₀ ≫ c = 𝟙 _)
    (x : ι → (Spec (.of K) ⟶ C)) (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    S.card ≤ 16 * d := by
  have hA : topologicalKrullDim A₀.toScheme = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension a₀
  have : Nontrivial A₀.toScheme := not_subsingleton_iff_nontrivial.mp fun hSub ↦ by
    have hZero : topologicalKrullDim A₀.toScheme = 0 :=
      topologicalKrullDim_eq_zero_iff_subsingleton.mpr hSub
    rw [hA] at hZero
    have hp : (0 : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.succ_pos m
    exact hp.ne' hZero
  exact agreement_count_at_three_of_surjective_divisorFamily A₀ S m d D
    (curve_projection_surjective_of_mono_abelClass a₀ d D b hb)
    e₀ he₀ r e he hNine x₀ hx₀ x hx hDistinct τ hτ hAgree

#print axioms agreement_count_at_three_of_surjective_divisorFamily
#print axioms agreement_count_at_three_of_mono_abelClass

end
end GonalityDensity
