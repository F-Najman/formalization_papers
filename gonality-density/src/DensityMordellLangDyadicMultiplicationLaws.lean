import DensityMordellLangDyadicProjectiveForms
import DensityMordellLangActualProjectiveHeight

/-! # Dyadic multiplication formulas in the coordinates of the chosen height -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
local notation "T" => Additive ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ J.toOver)

/-- A slice of a power-coordinate presentation in which all but the first
index are equal. -/
noncomputable def dyadicChartForms {σ : Type*} {m : ℕ}
    (F : (Fin (m+1) → σ) → MvPolynomial (Fin (m+1) → σ) k) (r : ℕ) (b j : σ) :=
  iterateCoordinateForms F r (Fin.cons (α := fun _ ↦ σ) j (fun _ ↦ b))

/-- Each law takes inputs on one fixed Veronese model and returns the
original symmetric coordinates of [2^r]x, up to a nonzero scalar.
The law index may depend on the point. Degree and joint coefficient
height bounds are uniform over all indices and all powers of two. -/
theorem exists_heightModel_dyadicMultiplicationLaws (D : AbelianProjectiveHeightData J) :
    ∃ m : ℕ, ∃ (F : (Fin (m+1) → D.index) → MvPolynomial (Fin (m+1) → D.index) k) (B : ℝ),
      0 ≤ B ∧ (∀ j, (F j).IsHomogeneous 4) ∧ (∀ r b j, (dyadicChartForms F r b j).IsHomogeneous (4^r)) ∧
      (∀ r (x : T), ∃ (b : D.index) (c : k), c ≠ 0 ∧
        (fun j ↦ MvPolynomial.aeval (projectivePowerCoordinates (m+1) (D.coordinates x)) (dyadicChartForms F r b j)) =
          c • D.coordinates ((2^r : ℕ) • x)) ∧
      (∀ r : ℕ, ∀ {I : Type u} [Finite I] (b j : I → D.index) (a : I → (Fin (m+1) → D.index) →₀ ℕ),
        Height.logHeightAff (fun t ↦ (dyadicChartForms F r (b t) (j t)).coeff (a t)) ≤ (4:ℝ)^r*B) := by
  classical
  let := D.finiteIndex
  let := D.nontrivialIndex
  let := D.closedEmbedding
  have hcub := cubicalLineBundleClass_of_projectiveEmbedding J D.embedding D.overBase
    (LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1)))
  obtain ⟨m,hm,F,B,hB,hF,he,hh⟩ := exists_dyadicProjectiveForms_of_cubicalEmbedding J D.embedding
    D.symmetricClass hcub D.coordinates D.coordinates_nonzero D.representsPoint
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let word (b j : D.index) : Fin (m+1) → D.index := Fin.cons j (fun _ : Fin m ↦ b)
  refine ⟨m,F,B,hB,(fun j ↦ by simpa [iterateCoordinateForms,MvPolynomial.aeval_X_left_apply] using hF 1 j),fun r b j ↦ hF r _,?_,?_⟩
  · intro r x
    obtain ⟨c,hc,h⟩ := he r x
    let y := D.coordinates ((2^r : ℕ) • x)
    obtain ⟨b,hb⟩ := Function.ne_iff.mp (D.coordinates_nonzero ((2^r : ℕ) • x))
    refine ⟨b,c*y b^m,mul_ne_zero hc (pow_ne_zero _ hb),?_⟩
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

#print axioms GonalityDensity.exists_heightModel_dyadicMultiplicationLaws
