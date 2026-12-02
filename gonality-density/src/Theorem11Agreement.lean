import SectionFiveDVRArithmetic
import DensityAbelFamilyAtThree
import Theorem11AgreementTransport

/-! # The agreement estimate for Theorem 1.1 -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open Scheme

namespace SectionFive

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K : Type} [Field k] [Finite k]
  [Field K] [Algebra k K] [IsAlgClosed K] [IsGalois k K]
  {C₀ : Scheme} (c₀ : C₀ ⟶ Spec (.of k)) [IsProper c₀]
  [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]

local instance : RelativeDimensionLE 1 c₀ :=
  relativeDimensionLE_of_smoothOfRelativeDimension 1 c₀

local notation "g" => Spec.algebraMap k K
local notation "C" => pullback c₀ g
local notation "c" => pullback.snd c₀ g

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a finite field, a varying divisor family of degree `d` bounds the number
of distinct geometric points where its Frobenius agrees with a geometric automorphism. -/
theorem agreement_count_of_hasVaryingResidueDivisorFamily
    (d : ℕ) (H : HasVaryingResidueDivisorFamily c₀ d)
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]
    (e : ℕ) (he : Nat.card k = p ^ e)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of K) ⟶ C))
    (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    (S.card : ℝ) ≤ (Real.sqrt (Nat.card k) + 1)^2 * (d : ℝ) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨l, hl⟩ := hS
    obtain ⟨A, m, hA, D, hVary, σ, hσ, j, hj, hjOver⟩ := H
    let : Fintype σ := Fintype.ofFinite σ
    let : C₀.Over (Spec (.of k)) := ⟨c₀⟩
    have : SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c₀›
    have : GeometricallyIntegral (C₀ ↘ Spec (.of k)) := ‹GeometricallyIntegral c₀›
    have : IsProper (C₀ ↘ Spec (.of k)) := ‹IsProper c₀›
    have : Nonempty C₀ := ⟨pullback.fst c₀ g (x l (IsLocalRing.closedPoint K))⟩
    have : IsIntegral C₀ := GeometricallyIntegral.isIntegral_of_subsingleton c₀
    have : C₀.IsCurveOver k := ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension c₀⟩
    have hCart := (mem_relativeEffectiveCartierSubfunctor_obj_iff c₀).mp D.val.property
    have hDom := curve_projection_surjective_of_varying_geometric_cartier_fibres
      A.toOver.hom D.val.val hCart d (fun y ↦ congrFun D.property y) hVary
    exact agreement_count_over_finiteField_of_surjective_divisorFamily (C₀ := C₀) (K := K)
      A S m d D hDom j hjOver p e he Nat.card_pos (x l) (hx l) x hx hDistinct τ hτ hAgree
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted bound on a degree-`e` residue fibre, using the original agreement
points and automorphism from the geometric prime-field fibre. -/
theorem prime_agreement_count_of_hasVaryingResidueDivisorFamily
    (d : ℕ) (H : HasVaryingResidueDivisorFamily c₀ d)
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]
    (e : ℕ) (he : Nat.card k = p ^ e)
    {k₀ : Type} [Field k₀] [CharP k₀ p]
    {Cprime : Scheme} (cprime : Cprime ⟶ Spec (.of k₀))
    (gprime : Spec (.of K) ⟶ Spec (.of k₀)) (hp : Nat.card k₀ = p)
    (π : C₀ ⟶ Cprime) (E : C ≅ pullback cprime gprime)
    (hFst : E.hom ≫ pullback.fst cprime gprime = pullback.fst c₀ g ≫ π)
    (hSnd : E.hom ≫ pullback.snd cprime gprime = c)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of K) ⟶ pullback cprime gprime))
    (hx : ∀ l, x l ≫ pullback.snd cprime gprime = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : pullback cprime gprime ⟶ pullback cprime gprime) [IsIso τ]
    (hτ : τ ≫ pullback.snd cprime gprime = pullback.snd cprime gprime)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ primeGeometricFrobeniusIterate cprime gprime hp e) :
    (S.card : ℝ) ≤ (Real.sqrt (p ^ e : ℕ) + 1)^2 * (d : ℝ) := by
  obtain ⟨y, τq, hIso, hy, hyDistinct, hτq, hyAgree⟩ :=
    exists_transported_prime_agreement c₀ p e he cprime gprime hp π E hFst hSnd S
      x hx hDistinct τ hτ hAgree
  rw [← he]
  exact agreement_count_of_hasVaryingResidueDivisorFamily c₀ d H p e he S
    y hy hyDistinct τq hτq hyAgree

#print axioms agreement_count_of_hasVaryingResidueDivisorFamily
#print axioms prime_agreement_count_of_hasVaryingResidueDivisorFamily

end
end SectionFive
