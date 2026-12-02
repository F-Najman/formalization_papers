import DensityMordellLangProjectiveSegrePointOver
import DensityMordellLangSegreFrameLawsOverExtensions

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace GonalityDensity
universe u
noncomputable section

variable {k L : Type u} [Field k] [NumberField k] [Field L] [Algebra k L] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The projective Segre coordinates of an actual pair of points over any
extension field are the products of the coordinates of the two projections. -/
theorem abelianSegrePairEmbedding_pointOver (D : AbelianProjectiveHeightData J)
    (q : Spec (.of L) ⟶ (J.toOver ⊗ J.toOver).left)
    (a b : D.index → L) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : segreCoordinates a b ≠ 0)
    (ha' : q ≫ (CartesianMonoidalCategory.fst J.toOver J.toOver).left ≫ D.embedding =
      polynomialProjectivePointOver (k := k) a ha)
    (hb' : q ≫ (CartesianMonoidalCategory.snd J.toOver J.toOver).left ≫ D.embedding =
      polynomialProjectivePointOver (k := k) b hb) :
    q ≫ abelianSegrePairEmbedding J D.embedding D.overBase =
      polynomialProjectivePointOver (k := k) (segreCoordinates a b) hab := by
  let d := cubeProductMap D.embedding D.embedding D.overBase D.overBase
  let base := Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule D.index k)
  have hfst : (q ≫ d) ≫ pullback.fst base base = polynomialProjectivePointOver (k := k) a ha := by
    rw [Category.assoc, cubeProductMap_fst]
    exact ha'
  have hsnd : (q ≫ d) ≫ pullback.snd base base = polynomialProjectivePointOver (k := k) b hb := by
    rw [Category.assoc, cubeProductMap_snd]
    exact hb'
  have hbase : polynomialProjectivePointOver (k := k) a ha ≫ base =
      polynomialProjectivePointOver (k := k) b hb ≫ base := by
    simp only [← hfst, ← hsnd, Category.assoc, pullback.condition]
  have hpair : q ≫ d = pullback.lift _ _ hbase := by
    apply pullback.hom_ext
    · change (q ≫ d) ≫ pullback.fst base base = pullback.lift _ _ hbase ≫ pullback.fst base base
      rw [pullback.lift_fst]
      exact hfst
    · change (q ≫ d) ≫ pullback.snd base base = pullback.lift _ _ hbase ≫ pullback.snd base base
      rw [pullback.lift_snd]
      exact hsnd
  rw [abelianSegrePairEmbedding, ← Category.assoc]
  change (q ≫ d) ≫ _ = _
  rw [hpair]
  exact polynomialProjectivePointOver_segre a b ha hb hab hbase

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
theorem exists_projectiveSumOrDifferenceLaws_at_pairProjections (D : AbelianProjectiveHeightData J) :
    let j₀ := (CartesianMonoidalCategory.fst J.toOver J.toOver).left ≫ D.embedding
    let j₁ := (CartesianMonoidalCategory.snd J.toOver J.toOver).left ≫ D.embedding
    let g := (abelianSumDifference J).left
    ∃ m : ℕ, 0 < m ∧ ∃ P : Bool → D.index → (Fin m → D.index) → MvPolynomial (D.index × D.index) k,
      (∀ s i j, (P s i j).IsHomogeneous (2*m)) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (q : Spec (.of L) ⟶ (J.toOver ⊗ J.toOver).left)
        (a₀ a₁ b₀ b₁ : D.index → L)
        (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0),
        q ≫ j₀ = polynomialProjectivePointOver (k := k) a₀ ha₀ →
        q ≫ j₁ = polynomialProjectivePointOver (k := k) a₁ ha₁ →
        (q ≫ g) ≫ j₀ = polynomialProjectivePointOver (k := k) b₀ hb₀ →
        (q ≫ g) ≫ j₁ = polynomialProjectivePointOver (k := k) b₁ hb₁ →
        ∀ s i,
          ∃ c : L, (c ≠ 0 ↔ (if s then b₁ i else b₀ i) ≠ 0) ∧
            (fun j => MvPolynomial.aeval (segreCoordinates a₀ a₁) (P s i j)) =
              c • projectivePowerCoordinates m (if s then b₀ else b₁) := by

  obtain ⟨m, hm, P, hP, hEval⟩ := exists_projectiveSumOrDifferenceLaws_overExtensions D
  refine ⟨m, hm, P, hP, ?_⟩
  intro L' _ _ q a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ hqa₀ hqa₁ hqb₀ hqb₁
  have hn {a b : D.index → L'} (ha : a ≠ 0) (hb : b ≠ 0) : segreCoordinates a b ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    exact Function.ne_iff.mpr ⟨(i,j), mul_ne_zero hi hj⟩
  have ha := hn ha₀ ha₁
  have hb := hn hb₀ hb₁
  have hqa := abelianSegrePairEmbedding_pointOver D q a₀ a₁ ha₀ ha₁ ha hqa₀ hqa₁
  have hqb := abelianSegrePairEmbedding_pointOver D (q ≫ (abelianSumDifference J).left)
    b₀ b₁ hb₀ hb₁ hb (by simpa only [Category.assoc] using hqb₀)
      (by simpa only [Category.assoc] using hqb₁)
  exact hEval L' q a₀ a₁ b₀ b₁ ha hb hqa (by simpa only [Category.assoc] using hqb)

end
end GonalityDensity

#print axioms GonalityDensity.abelianSegrePairEmbedding_pointOver

#print axioms GonalityDensity.exists_projectiveSumOrDifferenceLaws_at_pairProjections
