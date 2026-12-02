import DensitySliceProjective
import DensityAbelFamilyAtThree
import DensityAbelianSpecializationDimension
import ModularCanonicalThreeAgreement
import ModularCanonicalThreeSporadicity

/-! # The degree-nine contradiction on the actual modular special fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open Scheme
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

set_option maxHeartbeats 1200000
attribute [local instance] MvPolynomial.gradedAlgebra

local instance ternaryPrime : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance ternaryGeometricAlgebra : Algebra TernaryNine TernaryGeom :=
  ((IsAlgClosed.lift : TernaryNine →ₐ[ZMod 3] TernaryGeom).toRingHom).toAlgebra

local instance ternaryGeometricTower : IsScalarTower (ZMod 3) TernaryNine TernaryGeom :=
  IsScalarTower.of_algebraMap_eq fun x =>
    ((IsAlgClosed.lift : TernaryNine →ₐ[ZMod 3] TernaryGeom).commutes x).symm

local instance ternaryGeometricGalois : IsGalois TernaryNine TernaryGeom := by
  have := Algebra.IsAlgebraic.tower_top (K := ZMod 3) TernaryNine (A := TernaryGeom)
  exact ⟨⟩

local instance ternaryGeometricChar : CharP TernaryGeom 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) TernaryGeom).injective 3

local notation "Curv" => densityModularThreeNine
local notation "str" => densityModularThreeNineStructure

local instance ternaryCurveOver (n : ℕ) : (Curv n).Over (baseField TernaryNine) := ⟨str n⟩

local instance ternaryCurveSmooth (n : ℕ) : SmoothOfRelativeDimension 1 (str n) :=
  (densityModularThreeNineStructure_good n).1

local instance ternaryCurveProper (n : ℕ) : IsProper (str n) :=
  (densityModularThreeNineStructure_good n).2.1

local instance ternaryCurveProper_over (n : ℕ) :
    IsProper ((Curv n) ↘ Spec (.of TernaryNine)) := ternaryCurveProper n

local instance ternaryCurveIntegral (n : ℕ) : GeometricallyIntegral (str n) :=
  (densityModularThreeNineStructure_good n).2.2

local instance ternaryCurveRelativeDimension (n : ℕ) : RelativeDimensionLE 1 (str n) :=
  relativeDimensionLE_of_smoothOfRelativeDimension 1 (str n)

local instance ternaryCurveIsIntegral (n : ℕ) : IsIntegral (Curv n) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (str n)

local instance ternaryIsCurve (n : ℕ) : (Curv n).IsCurveOver TernaryNine :=
  ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension (str n)⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the actual nine-element fibre, a finite-flat family with infinitely many geometric divisors
forces the numerical bound of Theorem 1.3(a) at three. -/
theorem ternary_density_threshold_of_varying_divisorFamily
    {σ : Type} [Fintype σ] [DecidableEq σ]
    (n m d : ℕ) (A : AbelianVariety TernaryNine)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    (D : (relativeEffectiveCartierDegreeSubfunctor (str n) d).toFunctor.obj
      (op (Over.mk A.toOver.hom)))
    (hVary : (Set.range (geometricCartierFibre A.toOver.hom D.val.val)).Infinite)
    (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ TernaryNine))
    [IsClosedImmersion j]
    (hj : j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ TernaryNine) = A.toOver.hom) :
    684 * (3 * 4 ^ n) ≤ 96 * d := by
  obtain ⟨τ, hτ, x, hx, hInj, hAgree⟩ := densityModularThreeNine_agreement n
  obtain ⟨t⟩ : Nonempty (ternaryAgreementPoints n) := by
    apply Finite.card_pos_iff.mp
    rw [card_ternaryAgreementPoints]
    positivity
  let : Fintype (ternaryAgreementPoints n) := Fintype.ofFinite _
  let S : Finset (ternaryAgreementPoints n) := Finset.univ
  have hDistinct : ∀ l ∈ S, ∀ u ∈ S, l ≠ u →
      x l (IsLocalRing.closedPoint TernaryGeom) ≠ x u (IsLocalRing.closedPoint TernaryGeom) :=
    fun _ _ _ _ h ↦ hInj.ne h
  have : SmoothOfRelativeDimension 1 (Curv n ↘ Spec (.of TernaryNine)) :=
    ternaryCurveSmooth n
  have : GeometricallyIntegral (Curv n ↘ Spec (.of TernaryNine)) :=
    ternaryCurveIntegral n
  have hCart := (mem_relativeEffectiveCartierSubfunctor_obj_iff (str n)).mp D.val.property
  have hDom := curve_projection_surjective_of_varying_geometric_cartier_fibres
    A.toOver.hom D.val.val hCart d (fun y ↦ congrFun D.property y) hVary
  have hS : S.card ≤ 16 * d := by
    apply agreement_count_at_three_of_surjective_divisorFamily (C₀ := Curv n) (K := TernaryGeom)
      A S m d D hDom j hj 3 2 ternaryNine_card (by simpa using ternaryNine_card)
      (x t) (hx t) x hx hDistinct τ.hom hτ
    intro l _
    exact (hAgree l).symm
  have hCard : S.card = 342 * 4 ^ n := by
    change Fintype.card (ternaryAgreementPoints n) = _
    rw [← Nat.card_eq_fintype_card, card_ternaryAgreementPoints]
  rw [hCard] at hS
  omega

set_option backward.isDefEq.respectTransparency false in
/-- On the actual nine-element fibre, a nonconstant finite-flat Abel family
forces the numerical bound of Theorem 1.3(a) at three. -/
theorem ternary_density_threshold_of_mono_abelClass
    {σ : Type} [Fintype σ] [DecidableEq σ]
    (n m d : ℕ) [HasPicardScheme (str n)] (A : AbelianVariety TernaryNine)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    (D : (relativeEffectiveCartierDegreeSubfunctor (str n) d).toFunctor.obj
      (op (Over.mk A.toOver.hom)))
    (b : Over.mk A.toOver.hom ⟶ picardScheme (str n)) [Mono b]
    (hb : effectiveDivisorPicardClass (str n) D = (picardSchemeRepresentableBy (str n)).homEquiv b)
    (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ TernaryNine))
    [IsClosedImmersion j]
    (hj : j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ TernaryNine) = A.toOver.hom) :
    684 * (3 * 4 ^ n) ≤ 96 * d := by
  have hdim : topologicalKrullDim A.toScheme = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension A.toOver.hom
  have : Nontrivial A.toScheme := not_subsingleton_iff_nontrivial.mp fun hSub ↦ by
    have hZero : topologicalKrullDim A.toScheme = 0 :=
      topologicalKrullDim_eq_zero_iff_subsingleton.mpr hSub
    rw [hdim] at hZero
    have hp : (0 : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.succ_pos m
    exact hp.ne' hZero
  have : SmoothOfRelativeDimension 1 (Curv n ↘ Spec (.of TernaryNine)) :=
    ternaryCurveSmooth n
  have : HasPicardScheme (Curv n ↘ Spec (.of TernaryNine)) :=
    inferInstanceAs (HasPicardScheme (str n))
  have hInf := infinite_geometric_parameter_points A.toOver.hom
  have hInj := geometricCartierFibre_injective_of_mono_abelClass
    (C := Curv n) A.toOver.hom d D b hb
  exact ternary_density_threshold_of_varying_divisorFamily n m d A D
    (Set.infinite_range_of_injective hInj) j hj

#print axioms ternary_density_threshold_of_varying_divisorFamily
#print axioms ternary_density_threshold_of_mono_abelClass

/-- A varying finite-flat divisor family on a positive-dimensional projective
abelian parameter of the actual special fibre. -/
def HasVaryingSpecialDivisorFamily (n d : ℕ) : Prop :=
  ∃ (A : AbelianVariety TernaryNine) (m : ℕ) (_ : SmoothOfRelativeDimension (m + 1) A.toOver.hom)
    (D : (relativeEffectiveCartierDegreeSubfunctor (str n) d).toFunctor.obj
      (op (Over.mk A.toOver.hom))),
    (Set.range (geometricCartierFibre A.toOver.hom D.val.val)).Infinite ∧
    ∃ (σ : Type) (_ : Finite σ)
      (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ TernaryNine)),
      IsClosedImmersion j ∧
      j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ TernaryNine) = A.toOver.hom

set_option backward.isDefEq.respectTransparency false in
/-- A positive-dimensional projective parameter mapping monomorphically to the
special Picard scheme gives a varying family. -/
theorem hasVaryingSpecialDivisorFamily_of_projective_mono_abelClass
    (n d : ℕ) [HasPicardScheme (str n)] (A : AbelianVariety TernaryNine)
    (hDim : 0 < A.dim)
    (hProj : letI : A.toScheme.Over (baseField TernaryNine) := ⟨A.toOver.hom⟩
      A.toScheme.IsProjectiveOver TernaryNine)
    (D : (relativeEffectiveCartierDegreeSubfunctor (str n) d).toFunctor.obj
      (op (Over.mk A.toOver.hom)))
    (b : Over.mk A.toOver.hom ⟶ picardScheme (str n)) [Mono b]
    (hb : effectiveDivisorPicardClass (str n) D = (picardSchemeRepresentableBy (str n)).homEquiv b) :
    HasVaryingSpecialDivisorFamily n d := by
  obtain ⟨m, hSmooth⟩ := exists_smoothOfRelativeDimension_succ_of_abelian_dim_pos A hDim
  have hdim : topologicalKrullDim A.toScheme = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension A.toOver.hom
  have : Nontrivial A.toScheme := not_subsingleton_iff_nontrivial.mp fun hSub ↦ by
    have hZero : topologicalKrullDim A.toScheme = 0 :=
      topologicalKrullDim_eq_zero_iff_subsingleton.mpr hSub
    rw [hdim] at hZero
    have hp : (0 : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.succ_pos m
    exact hp.ne' hZero
  have : SmoothOfRelativeDimension 1 (Curv n ↘ Spec (.of TernaryNine)) :=
    ternaryCurveSmooth n
  have : HasPicardScheme (Curv n ↘ Spec (.of TernaryNine)) :=
    inferInstanceAs (HasPicardScheme (str n))
  have := infinite_geometric_parameter_points A.toOver.hom
  have hInj := geometricCartierFibre_injective_of_mono_abelClass
    (C := Curv n) A.toOver.hom d D b hb
  let : A.toScheme.Over (baseField TernaryNine) := ⟨A.toOver.hom⟩
  have : A.toScheme.IsProjectiveOver TernaryNine := hProj
  obtain ⟨σ, hσ, j, hj⟩ := exists_polynomialProjectiveEmbedding (R := TernaryNine) (X := A.toScheme)
  exact ⟨A, m, inferInstance, D, Set.infinite_range_of_injective hInj, σ, hσ, j.left, hj, Over.w j⟩

#print axioms hasVaryingSpecialDivisorFamily_of_projective_mono_abelClass

set_option backward.isDefEq.respectTransparency false in
/-- A lift to the represented divisor scheme with closed Abel-class map
supplies the specialized family required by the numerical proof. -/
theorem hasVaryingSpecialDivisorFamily_of_closed_abel_lift
    (n d : ℕ) [HasPicardScheme (str n)] (A : AbelianVariety TernaryNine)
    (hDim : 0 < A.dim)
    (hProj : letI : A.toScheme.Over (baseField TernaryNine) := ⟨A.toOver.hom⟩
      A.toScheme.IsProjectiveOver TernaryNine)
    {H : Over (baseField TernaryNine)}
    (r : (relativeEffectiveCartierDegreeSubfunctor (str n) d).toFunctor.RepresentableBy H)
    (w : Over.mk A.toOver.hom ⟶ H)
    [IsClosedImmersion (w ≫ effectiveDivisorAbelMorphism (str n) r).left] :
    HasVaryingSpecialDivisorFamily n d := by
  let α := w ≫ effectiveDivisorAbelMorphism (str n) r
  have : Mono α.left := inferInstanceAs (Mono (w ≫ effectiveDivisorAbelMorphism (str n) r).left)
  have hm : Mono α := Over.mono_of_mono_left α
  exact hasVaryingSpecialDivisorFamily_of_projective_mono_abelClass n d A hDim hProj
    (r.homEquiv w) α (homEquiv_comp_effectiveDivisorAbelMorphism (str n) r w).symm

#print axioms hasVaryingSpecialDivisorFamily_of_closed_abel_lift

/-- The remaining arithmetic and specialization premise for the density proof. -/
def HasLevelDivisorSpecialization (n : ℕ) : Prop :=
  ∀ d, 96 * d < 684 * (3 * 4 ^ n) →
    ¬ (SporadicLifts.pointsOfDegree (densityModularThreeGenericStructure n) d).Finite →
    HasVaryingSpecialDivisorFamily n d

/-- The actual characteristic-three agreement points rule out the proposed
specialized families below the numerical density threshold. -/
theorem not_hasVaryingSpecialDivisorFamily_of_below_threshold
    (n d : ℕ) (hd : 96 * d < 684 * (3 * 4 ^ n)) :
    ¬ HasVaryingSpecialDivisorFamily n d := by
  classical
  rintro ⟨A, m, hA, D, hVary, σ, hσ, j, hj, hjOver⟩
  let : Fintype σ := Fintype.ofFinite σ
  exact hd.not_ge (ternary_density_threshold_of_varying_divisorFamily n m d A D hVary j hjOver)

/-- The specialized-divisor input implies the actual generic-fibre density bound. -/
theorem densityModularThreeGeneric_densityBound_of_divisorSpecialization
    (n : ℕ) (h : HasLevelDivisorSpecialization n) :
    SporadicLifts.DensityBound (densityModularThreeGenericStructure n) (684 * (3 * 4 ^ n)) 96 := by
  intro d hd
  by_contra hInf
  exact not_hasVaryingSpecialDivisorFamily_of_below_threshold n d hd (h d hd hInf)

/-- Theorem 1.5 on the canonical rational curves, from the specialized-divisor input. -/
theorem theorem15_sporadic_of_divisorSpecialization (h : ∀ n, HasLevelDivisorSpecialization n) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ n, a n ≠ -9317) ∧
      (∀ n, IsIn1225b2IsogenyClass (a n)) ∧ ∀ n,
        ∃ (x : densityModularThreeGeneric n) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level n)),
          SporadicLifts.IsSporadic (densityModularThreeGenericStructure n) x ∧
          (densityModularThreeGenericStructure n).residueDegree x ≤ 6 * 3 * 4 ^ n ∧
          (f ≫ densityModularThreeGenericOpen n) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a n :=
  theorem15_sporadic_on_canonicalThreeModels fun n ↦
    densityModularThreeGeneric_densityBound_of_divisorSpecialization n (h n)

#print axioms not_hasVaryingSpecialDivisorFamily_of_below_threshold
#print axioms densityModularThreeGeneric_densityBound_of_divisorSpecialization
#print axioms theorem15_sporadic_of_divisorSpecialization


end
end NajmanSupersingular.YOneModel
