import DensityMordellLangOriginalChartAffineCoordinates
import DensityMordellLangFullChartJetCoordinates

/-! # The sharp rational center bound for all actual chart coordinates -/

open MvPolynomial Height HomogeneousLocalization

namespace GonalityDensity

universe u

variable {k α σ : Type u} [Field k] [NumberField k] [Fintype α] [Fintype σ]
  [DecidableEq α] [DecidableEq σ] {n : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The parameter and complementary coordinate tuple costs the original
projective height once, up to the bounded coordinate-frame constant. -/
theorem logHeightAff_actual_full_chart_center_le
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → k) (i : Fin (n+1))
    (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k))
    (hzero : b none = M i) (hsucc : ∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j))
    (χ : (MvPolynomial α k ⧸ I.toIdeal) →ₐ[k] k)
    (hconst : ∀ c : k, χ (gradedPolynomialProjection I M (C c)) = c)
    (hu : IsUnit (χ (gradedPolynomialProjection I M (normalizedProjectionDenominator i 1)))) :
    let H := I.quotientGrading
    let g := gradedPolynomialProjection I M
    let p := gradedPolynomialFrame I b
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates H g p i
    let φ := projectionChartPointAlgHom g i 1 one_ne_zero χ.toRingHom hconst hu
    logHeightAff (fun j => φ (fullEtaleChartCoordinate (k := k) (σ := Fin n) y j)) ≤
      totalWeight k * Real.log (Nat.card α) +
        Height.logHeight (fun ij : Option (σ ⊕ Fin n) × α => b ij.1 ij.2) +
        Height.logHeight (fun a : α => χ (Ideal.Quotient.mk I.toIdeal (X a))) := by
  intro H g p A ρ y φ
  have hx : χ.toRingHom.comp (Ideal.Quotient.mk I.toIdeal) =
      MvPolynomial.eval (fun a : α => χ (Ideal.Quotient.mk I.toIdeal (X a))) := by
    have hh := show χ.comp (Ideal.Quotient.mkₐ k I.toIdeal) = MvPolynomial.aeval _ by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
    exact congrArg AlgHom.toRingHom hh
  exact (logHeightAff_projectionChartFullCenter_le I M i b hzero hsucc χ.toRingHom hconst hu).trans
    (gradedPolynomialFrame_point_height I b _ χ.toRingHom hx)

#print axioms logHeightAff_actual_full_chart_center_le

end GonalityDensity
