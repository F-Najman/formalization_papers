import DensityMordellLangDyadicMultiplicationLaws
import DensityMordellLangDyadicProjectiveFormsOverExtensions

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
/-- Each law takes inputs on one fixed Veronese model and returns the
original symmetric coordinates of [2^r]x, up to a nonzero scalar.
The law index may depend on the point. Degree and joint coefficient
height bounds are uniform over all indices and all powers of two. -/
theorem exists_heightModel_dyadicMultiplicationLaws_overExtensions (D : AbelianProjectiveHeightData J) :
    ∃ m : ℕ, ∃ (F : (Fin (m+1) → D.index) → MvPolynomial (Fin (m+1) → D.index) k) (B : ℝ),
      0 ≤ B ∧ (∀ j, (F j).IsHomogeneous 4) ∧ (∀ r b j, (dyadicChartForms F r b j).IsHomogeneous (4^r)) ∧
      (∀ (L : Type u) [Field L] [Algebra k L],
        let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
        ∀ (v : T → D.index → L) (hv : ∀ x, v x ≠ 0),
        (∀ x, (Additive.toMul x).left ≫ D.embedding =
          polynomialProjectivePointOver (k := k) (v x) (hv x)) →
        ∀ r (x : T) (b : D.index), ∃ c : L, (c ≠ 0 ↔ (v ((2^r : ℕ) • x) b)^m ≠ 0) ∧
        (fun j ↦ MvPolynomial.aeval (projectivePowerCoordinates (m+1) (v x)) (dyadicChartForms F r b j)) =
          c • v ((2^r : ℕ) • x)) ∧
      (∀ r : ℕ, ∀ {I : Type u} [Finite I] (b j : I → D.index) (a : I → (Fin (m+1) → D.index) →₀ ℕ),
        Height.logHeightAff (fun t ↦ (dyadicChartForms F r (b t) (j t)).coeff (a t)) ≤ (4:ℝ)^r*B) := by
  classical
  let := D.finiteIndex
  let := D.nontrivialIndex
  let := D.closedEmbedding
  have hcub := cubicalLineBundleClass_of_projectiveEmbedding J D.embedding D.overBase
    (LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1)))
  obtain ⟨m,hm,F,hF,he⟩ := exists_dyadicProjectiveForms_overExtensions J D.embedding
    D.symmetricClass hcub
  have hQuartic j : (F j).IsHomogeneous 4 := by
    simpa [iterateCoordinateForms,MvPolynomial.aeval_X_left_apply] using hF 1 j
  obtain ⟨B,hB,hh⟩ := exists_iterated_quartic_coefficient_height_bound F hQuartic
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let word (b j : D.index) : Fin (m+1) → D.index := Fin.cons j (fun _ : Fin m ↦ b)
  refine ⟨m,F,B,hB,(fun j ↦ by simpa [iterateCoordinateForms,MvPolynomial.aeval_X_left_apply] using hF 1 j),fun r b j ↦ hF r _,?_,?_⟩
  · intro L _ _
    dsimp only
    intro v hv hrep r x b
    obtain ⟨c,hc,h⟩ := he L v hv hrep r x
    let y := v ((2^r : ℕ) • x)
    refine ⟨c*y b^m, by rw [mul_ne_zero_iff, and_iff_right hc], ?_⟩
    funext j
    change MvPolynomial.aeval _ (iterateCoordinateForms F r (word b j)) = _
    rw [congrFun h (word b j)]
    change c * (∏ i : Fin (m+1), y (word b j i)) = (c*y b^m)*y j
    rw [Fin.prod_univ_succ]
    simp [word]
    ring
  · intro r I _ b j a
    exact hh r (fun t ↦ word (b t) (j t)) a

end GonalityDensity

#print axioms GonalityDensity.exists_heightModel_dyadicMultiplicationLaws_overExtensions
