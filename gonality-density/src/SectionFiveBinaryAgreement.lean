import SectionFiveGeneralDegree
import SectionFiveSupersingularAgreement

/-! # The characteristic-two count and threshold in Theorem 1.3(a) -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open NajmanSupersingular NajmanSupersingular.YOneModel

namespace SectionFive

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev BinaryFour := GaloisField 2 2

abbrev BinaryGeom := AlgebraicClosure (ZMod 2)

local instance : CharP BinaryGeom 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) BinaryGeom).injective 2

local instance : Algebra BinaryFour BinaryGeom :=
  ((IsAlgClosed.lift : BinaryFour →ₐ[ZMod 2] BinaryGeom).toRingHom).toAlgebra

local instance : IsScalarTower (ZMod 2) BinaryFour BinaryGeom :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    ((IsAlgClosed.lift : BinaryFour →ₐ[ZMod 2] BinaryGeom).commutes x).symm

local instance : IsGalois BinaryFour BinaryGeom := by
  have := Algebra.IsAlgebraic.tower_top (K := ZMod 2) BinaryFour (A := BinaryGeom)
  exact ⟨⟩

abbrev binaryBaseChange : baseField BinaryGeom ⟶ baseField BinaryFour :=
  Spec.algebraMap BinaryFour BinaryGeom

theorem binaryFour_card : Nat.card BinaryFour = 2 ^ 2 :=
  GaloisField.card 2 2 (by decide)

theorem binaryLevel_ne_zero (n : ℕ) (h2 : ¬ 2 ∣ n) (K : Type) [Field K] [CharP K 2] :
    (n : K) ≠ 0 :=
  (not_congr (CharP.cast_eq_zero_iff K 2 n)).mpr h2

variable (n : ℕ) [NeZero n] (hn : 4 ≤ n) (h2 : ¬ 2 ∣ n)

/-- Markings on the supersingular elliptic curve in characteristic two,
viewed as distinct points of the fine modular scheme. -/
abbrev BinaryAgreementPointsOver (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :=
  gammaOneClassifiedPoints (binarySupersingular K) (binaryLevel_ne_zero n h2 K) hn

abbrev BinaryAgreementPoints := BinaryAgreementPointsOver n hn h2 BinaryGeom

theorem primitiveCount_eq_twentyFour_mul_binaryAgreementPointsOver
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    primitiveCount n = 24 * Nat.card (BinaryAgreementPointsOver n hn h2 K) := by
  have hc := card_binarySupersingularGammaOne (binaryLevel_ne_zero n h2 K) hn
  rw [← primitiveCount_eq_jordanTotient (n := n) (by omega)] at hc
  change (Nat.card (BinaryAgreementPointsOver n hn h2 K) : ℚ) = _ at hc
  have hc' : (primitiveCount n : ℚ) = (24 : ℚ) * Nat.card (BinaryAgreementPointsOver n hn h2 K) := by
    push_cast at hc
    linarith
  exact_mod_cast hc'

instance binaryAgreementPointsOver_finite (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    Finite (BinaryAgreementPointsOver n hn h2 K) := by
  apply Nat.finite_of_card_ne_zero
  have h := primitiveCount_eq_twentyFour_mul_binaryAgreementPointsOver n hn h2 K
  have hp := primitiveCount_pos (n := n) (by omega)
  omega

instance binaryAgreementPointsOver_nonempty (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    Nonempty (BinaryAgreementPointsOver n hn h2 K) := by
  apply Finite.card_pos_iff.mp
  have h := primitiveCount_eq_twentyFour_mul_binaryAgreementPointsOver n hn h2 K
  have hp := primitiveCount_pos (n := n) (by omega)
  omega

section Compactification

attribute [local instance] MvPolynomial.gradedAlgebra

variable {C₀ : Scheme} (c₀ : C₀ ⟶ baseField BinaryFour)
  (i₀ : geometricCurve n BinaryFour ⟶ C₀) (hi₀ : i₀ ≫ c₀ = structureMap n BinaryFour)
  [IsOpenImmersion i₀] [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]

local instance : RelativeDimensionLE 1 c₀ := relativeDimensionLE_of_smoothOfRelativeDimension 1 c₀

include hi₀ in
/-- Frobenius and an extending diamond agree at the classified binary supersingular points. -/
theorem binaryCompactification_agreement :
    let C := pullback c₀ binaryBaseChange
    let s := pullback.snd c₀ binaryBaseChange
    ∃ D : C ≅ C, D.hom ≫ s = s ∧
      ∃ x : BinaryAgreementPoints n hn h2 → (baseField BinaryGeom ⟶ C),
        (∀ t, x t ≫ s = 𝟙 _) ∧
        Function.Injective (fun t ↦ x t (IsLocalRing.closedPoint BinaryGeom)) ∧
        ∀ t, x t ≫ baseChangedFrobenius binaryBaseChange 2 binaryFour_card c₀ =
          x t ≫ D.hom := by
  have : Nonempty (gammaOneClassifiedPoints (binarySupersingular BinaryGeom)
      (binaryLevel_ne_zero n h2 BinaryGeom) hn) :=
    binaryAgreementPointsOver_nonempty n hn h2 BinaryGeom
  exact supersingularCompactification_agreement n hn 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2)
    (binarySupersingular BinaryGeom) (binarySupersingular_isSupersingular BinaryGeom)
    (binaryLevel_ne_zero n h2 BinaryGeom) binaryBaseChange c₀ i₀ hi₀ binaryFour_card

include hn h2 hi₀ in
set_option backward.isDefEq.respectTransparency false in
/-- On a smooth proper compactification over four elements, a varying degree-d
divisor family forces the bound J₂(n) ≤ 216d of Theorem 1.3(a). -/
theorem binary_density_threshold_of_varying_divisorFamily
    {σ : Type} [Fintype σ] [DecidableEq σ] (m d : ℕ) (A : AbelianVariety BinaryFour)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    (D : (relativeEffectiveCartierDegreeSubfunctor c₀ d).toFunctor.obj (op (Over.mk A.toOver.hom)))
    (hVary : letI : C₀.Over (baseField BinaryFour) := ⟨c₀⟩
      (Set.range (geometricCartierFibre A.toOver.hom D.val.val)).Infinite)
    (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ BinaryFour)) [IsClosedImmersion j]
    (hj : j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ BinaryFour) = A.toOver.hom) :
    primitiveCount n ≤ 216 * d := by
  have : Finite (gammaOneClassifiedPoints (binarySupersingular BinaryGeom)
      (binaryLevel_ne_zero n h2 BinaryGeom) hn) :=
    binaryAgreementPointsOver_finite n hn h2 BinaryGeom
  have : Nonempty (gammaOneClassifiedPoints (binarySupersingular BinaryGeom)
      (binaryLevel_ne_zero n h2 BinaryGeom) hn) :=
    binaryAgreementPointsOver_nonempty n hn h2 BinaryGeom
  have h := supersingular_card_le_of_varying_divisorFamily n hn 2
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2) (binarySupersingular BinaryGeom)
    (binarySupersingular_isSupersingular BinaryGeom) (binaryLevel_ne_zero n h2 BinaryGeom)
    c₀ i₀ hi₀ binaryFour_card m d A D hVary j hj
  have hc := primitiveCount_eq_twentyFour_mul_binaryAgreementPointsOver n hn h2 BinaryGeom
  change Nat.card (BinaryAgreementPointsOver n hn h2 BinaryGeom) ≤ 9 * d at h
  omega

end Compactification

#print axioms primitiveCount_eq_twentyFour_mul_binaryAgreementPointsOver
#print axioms binaryCompactification_agreement
#print axioms binary_density_threshold_of_varying_divisorFamily

end
end SectionFive
