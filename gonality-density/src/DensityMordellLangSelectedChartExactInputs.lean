import DensityMordellLangActualChartProperCutAlternative
import DensityMordellLangProjectiveChartCoordinateGenerators
import DensityMordellLangDegreeCappedChartMultiplication
import DensityMordellLangSelectOriginalProjectionChart

open MvPolynomial BigOperators

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- All coordinate identities for the actual chart of a selected normalized factor. -/
theorem selectedChart_exact_coordinates
    {k α γ : Type u} [Field k] [NumberField k] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {n : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → ℕ) (i : Fin (n+1))
    (b : Module.Basis (Option (γ ⊕ Fin n)) k (α → k))
    (hb : b none = fun l => (M i l : k))
    (hs : ∀ j : Fin n, b (some (.inr j)) = fun l => (M (i.succAbove j) l : k)) :
    let g := gradedPolynomialProjection I (fun i j => (M i j : k))
    let p := gradedPolynomialFrame I b
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates I.quotientGrading g p i
    let x := fun l => projectionChartReadCone g i 1 (p (X l))
    let orig := fun a => projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X a))
    x none = 1 ∧ Algebra.adjoin k (Set.range x) = ⊤ ∧
    (∀ l, x (some l) = fullEtaleChartCoordinate (k := k) (σ := Fin n) y l) ∧
    (∀ a, orig a = aeval (fun l => x (some l)) (originalProjectionAffineForm b a)) := by
  intro g p A ρ y x orig
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  obtain ⟨_,h0,hX⟩ := gradedPolynomialFrame_compatibility I
    (fun i j => (M i j : k)) b i hb hs
  have hn : normalizedProjectionDenominator i (1:k) = X i := by
    simp [normalizedProjectionDenominator]
  have hsome (l : γ ⊕ Fin n) :
      x (some l) = fullEtaleChartCoordinate (k := k) (σ := Fin n) y l := by
    cases l with
    | inl l => rfl
    | inr l =>
      change projectionChartReadCone g i 1 (p (X (some (.inr l)))) = ρ (X l)
      rw [hX l, projectionChartCoordinateHom_X_eq_readCone]
  refine ⟨?_,?_,hsome,?_⟩
  · change projectionChartReadCone g i 1 (p (X none)) = 1
    rw [h0, ← hn]
    exact projectionChartReadCone_denominator g i 1
  · exact adjoin_projectionChartReadCone_coordinates_eq_top g i 1 one_ne_zero
      ((Ideal.Quotient.mkₐ k I.toIdeal).comp (projectionPullback b))
      (gradedPolynomialFrame_surjective I b) (by intro a; simp [g,gradedPolynomialProjection,projectionPullback, ← MvPolynomial.algebraMap_eq])
  · intro a
    simp only [hsome]
    exact (originalProjectionAffineForm_aeval I (fun i j => (M i j : k)) i b hb hs a).symm

/-- The selected cone representative computes the parameters of its actual chart. -/
theorem selectedChart_exact_parameter_point
    {k α : Type u} [Field k] [NumberField k] [Fintype α] [DecidableEq α] {n : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule α k))
    (M : Fin (n+1) → α → ℕ) (i : Fin (n+1))
    (z : α → k) (hz : ∀ F ∈ I.toIdeal, eval z F = 0)
    (hj : let g := gradedPolynomialProjection I (fun i j => (M i j : k))
      coneRationalEvaluation I.toIdeal z hz (g (X i)) ≠ 0) :
    let χ := coneRationalEvaluation I.toIdeal z hz
    let g := gradedPolynomialProjection I (fun i j => (M i j : k))
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    aeval z (projectionLinearForm (fun i j => (M i j : k)) i) ≠ 0 ∧
    ∀ (hconst : ∀ a : k, χ (g (C a)) = a)
      (hu : IsUnit (χ (g (normalizedProjectionDenominator i 1)))) (j : Fin n),
      projectionChartPointAlgHom g i 1 one_ne_zero χ.toRingHom hconst hu
        (etaleCoordinate (k := k) j) = factorParameterChartCoordinates (k := k) M i z j := by
  intro χ g A ρ
  have he (j : Fin (n+1)) :
      χ (g (X j)) = aeval z (projectionLinearForm (fun i j => (M i j : k)) j) := by
    change aeval z (projectionPullback (fun i j => (M i j : k)) (X j)) = _
    rw [show projectionPullback (fun i j => (M i j : k)) (X j) =
      projectionLinearForm (fun i j => (M i j : k)) j by simp [projectionPullback]]
  refine ⟨he i ▸ hj,?_⟩
  intro hconst hu j
  change HomogeneousLocalization.Away.lift I.quotientGrading χ.toRingHom hu (ρ (X j)) = _
  rw [projectionChartCoordinateHom_eval_X]
  simp [factorParameterChartCoordinates, normalizedProjectionDenominator, he]

#print axioms selectedChart_exact_parameter_point

#print axioms selectedChart_exact_coordinates

end GonalityDensity
