import DensityMordellLangActualFrameFieldValues

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators

namespace GonalityDensity
universe u

variable {k L : Type u} [Field k] [NumberField k] [Field L] [Algebra k L] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- The selected factor chart's actual generic field coordinates have a
projective representative whose normalized coordinates are exactly the
degree-one ratios used by the numerator and frame words. -/
theorem exists_actualFactorChartCoordinateModel (D : AbelianProjectiveHeightData J)
    {N : ℕ} (X : Over B) (e : X ⟶ J.toOver)
    (idx : Fin (N+2) ≃ D.index) (c : Fin (N+2)) (U : X.left.Opens)
    (hU : U = (e.left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) c) (hAff : IsAffineOpen U)
    (ρ : Sec X.hom U →ₐ[k] L) :
    let q := affineChartFieldPoint hAff ρ.toRingHom
    ∃ (a : D.index → L) (ha : a ≠ 0),
      q ≫ e.left ≫ D.embedding = polynomialProjectivePointOver (k := k) a ha ∧
      a (idx c) ≠ 0 ∧
      ∀ t : Fin (N+2),
        ρ ((e.left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx).appLE _ U hU.le
          (homogeneousFormChartRatio c (projectiveCoordinatePower 1 t))) =
          a (idx t) / a (idx c) := by
  let q := affineChartFieldPoint hAff ρ.toRingHom
  have hb : (q ≫ e.left ≫ D.embedding) ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule D.index k) =
      Spec.algebraMap k L := by
    rw [Category.assoc, Category.assoc, D.overBase, Over.w e]
    exact affineChartFieldPoint_overBase hAff X.hom ρ
  obtain ⟨a,ha,he⟩ := exists_polynomialProjectivePointOver_of_hom _ hb
  have hrep : q ≫ (e.left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx) =
      polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToFinLinear (k := k) idx := by
    rw [he, Category.assoc, Category.assoc]
  have hx t := affineChartFieldPoint_eval_projectiveRatio hAff ρ.toRingHom
    (e.left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx) idx c t hU.le 1 a ha hrep
  exact ⟨a,ha,he.symm,(hx c).1,fun t => by
    have he := (hx t).2
    rw [pow_one, pow_one] at he
    exact he⟩

end GonalityDensity

#print axioms GonalityDensity.exists_actualFactorChartCoordinateModel
