import DensityMordellLangPolarizedMorphismForms
import DensityMordellLangWeightedLineBundle

/-! # The initial homogeneous duplication formula for a cubical embedding -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [Fintype σ] [Nontrivial σ]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "H" => MvPolynomial.homogeneousSubmodule σ k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The closed embedding associated to a symmetric cubical class supplies
ambient degree-`4m` forms for the degree-`m` power of the duplication map. -/
theorem exists_projectiveDuplicationForms_of_cubicalEmbedding
    (J : AbelianVariety k) (f : J.toScheme ⟶ Proj H) [IsClosedImmersion f]
    (hSym : LineBundleClass.pullback (ι[J.toOver]).left
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1))) =
        LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1)))
    (hCube : CubicalLineBundleClass J (LineBundleClass.pullback f
      (LineBundleClass.mk (polynomialProjectiveTwist k σ 1)))) :
    ∃ (m : ℕ), 0 < m ∧ ∃ p : (Fin m → σ) → H (4 * m),
      (∀ (L : Type u) [Field L] [Algebra k L] (a : σ → L), a ∈ MvPolynomial.zeroLocus L
          (ProjectiveSpectrum.vanishingIdeal (Set.range f)).toIdeal →
        (∀ j, MvPolynomial.aeval a (p j).val = 0) → a = 0) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (q : Spec (.of L) ⟶ J.toScheme)
      (a : σ → L) (ha : a ≠ 0) (b : σ → L) (hb : b ≠ 0),
      q ≫ f = polynomialProjectivePointOver (k := k) a ha →
      q ≫ ((𝟙 J.toOver : J.toOver ⟶ J.toOver) ^ 2).left ≫ f =
        polynomialProjectivePointOver (k := k) b hb →
      ∃ c : L, c ≠ 0 ∧ (fun j ↦ MvPolynomial.aeval a (p j).val) =
        c • projectivePowerCoordinates m b := by
  let ℒ := LineBundleClass.mk (polynomialProjectiveTwist k σ 1)
  let g : J.toScheme ⟶ Proj H := ((𝟙 J.toOver : J.toOver ⟶ J.toOver) ^ 2).left ≫ f
  have hClass : LineBundleClass.pullback g ℒ = (LineBundleClass.pullback f ℒ) ^ 4 := by
    change LineBundleClass.pullback (((𝟙 J.toOver : J.toOver ⟶ J.toOver) ^ 2).left ≫ f) ℒ = _
    rw [← LineBundleClass.pullback_comp]
    simpa [Over.id_left] using
      abelianPullbackClass_natPow J (LineBundleClass.pullback f ℒ) hSym hCube
        J.toOver (𝟙 J.toOver) 2
  exact exists_projectiveForms_of_polarizedMorphism f g 4 (by decide) hClass

set_option backward.isDefEq.respectTransparency false in
/-- In coordinates on the rational point group, the same global forms
compute the power coordinates of `2 • x`. -/
theorem exists_rationalProjectiveDuplicationForms_of_cubicalEmbedding
    (J : AbelianVariety k) (f : J.toScheme ⟶ Proj H) [IsClosedImmersion f]
    (hSym : LineBundleClass.pullback (ι[J.toOver]).left
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1))) =
        LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1)))
    (hCube : CubicalLineBundleClass J (LineBundleClass.pullback f
      (LineBundleClass.mk (polynomialProjectiveTwist k σ 1))))
    (v : Additive ((𝟙_ (Over (Spec (.of k)))) ⟶ J.toOver) → σ → k)
    (hv : ∀ x, v x ≠ 0)
    (hCoordinates : ∀ x, polynomialProjectivePoint (v x) (hv x) =
      (Additive.toMul x).left ≫ f) :
    ∃ (m : ℕ), 0 < m ∧ ∃ p : (Fin m → σ) → H (4 * m),
      (∀ (L : Type u) [Field L] [Algebra k L] (a : σ → L), a ∈ MvPolynomial.zeroLocus L
          (ProjectiveSpectrum.vanishingIdeal (Set.range f)).toIdeal →
        (∀ j, MvPolynomial.aeval a (p j).val = 0) → a = 0) ∧
      ∀ x, ∃ c : k, c ≠ 0 ∧ (fun j ↦ MvPolynomial.aeval (v x) (p j).val) =
        c • projectivePowerCoordinates m (v (2 • x)) := by
  obtain ⟨m, hm, p, hp, hEval⟩ :=
    exists_projectiveDuplicationForms_of_cubicalEmbedding J f hSym hCube
  refine ⟨m, hm, p, hp, fun x ↦ ?_⟩
  have hd : (Additive.toMul x).left ≫ ((𝟙 J.toOver : J.toOver ⟶ J.toOver) ^ 2).left =
      (Additive.toMul (2 • x)).left := by
    rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id]
    rfl
  refine hEval k (Additive.toMul x).left (v x) (hv x) (v (2 • x)) (hv (2 • x)) ?_ ?_
  · rw [polynomialProjectivePointOver_self, hCoordinates]
  · rw [polynomialProjectivePointOver_self, hCoordinates, ← Category.assoc, hd]

end GonalityDensity

#print axioms GonalityDensity.exists_projectiveDuplicationForms_of_cubicalEmbedding

#print axioms GonalityDensity.exists_rationalProjectiveDuplicationForms_of_cubicalEmbedding
