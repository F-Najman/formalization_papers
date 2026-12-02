import DensityMordellLangBoundedFrameChartMultiplication
import DensityMordellLangActualProjectionFrame

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues HomogeneousLocalization
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Bounded local exact multiplication on an original selected projective
chart from the original homogeneous containing equations and bounded frame. -/
theorem exists_originalProjectiveChart_multiplication_lifts
    {k σ ι α : Type u} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ} (B₀ : ℕ) (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    ∃ (N E S : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (I : HomogeneousIdeal (homogeneousSubmodule α k))
      [IsDomain (MvPolynomial α k ⧸ I.toIdeal)]
      (M : Fin (n+1) → α → k) (i : Fin (n+1))
      (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)),
      (∀ a b', ∃ t : ℕ, t ≤ B₀ ∧ b a b' = (t : k)) →
      b none = M i →
      (∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j)) →
      ∀ (F : ι → MvPolynomial α k), (∀ a, (F a).IsHomogeneous (d a)) →
      (∀ a, F a ∈ I.toIdeal) →
      Ideal.span (Set.range (X : α → MvPolynomial α k)) ≤
        (Ideal.span (Set.range F ∪ Set.range (projectionLinearForm M))).radical →
      let H := I.quotientGrading
      let g := gradedPolynomialProjection I M
      let p := gradedPolynomialFrame I b
      Function.Injective g →
      let P := MvPolynomial (Fin n) k
      let A := projectionSourceChart g i 1
      let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
      letI : Algebra P A := ρ.toAlgebra
      letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
      letI : SMul k A := (ρ.comp MvPolynomial.C).toAlgebra.toSMul
      let y := projectionChartComplementaryCoordinates H g p i
      let x : Option (σ ⊕ Fin n) → A := fun v ↦ projectionChartReadCone g i 1 (p (X v))
      let B := criticalLowMonomials σ N
      let u (j : B) : A := MvPolynomial.aeval y (monomial j.val 1)
      let V := Option (σ × B × B) × weightedAuxiliaryBox (fun _ : Fin n ↦ E)
      ∃ (j₀ : B) (δ : P) (M : Option (σ ⊕ Fin n) → Matrix B B P) (v : V → k),
        u j₀ = 1 ∧ δ ≠ 0 ∧
        (∀ l b, ρ δ * (x l * u b) = ∑ a, ρ (M l a b) * u a) ∧
        (∀ l a b t, (M l a b).degreeOf t ≤ E+1) ∧
        (∀ l a b, (M l a b).support.card ≤ S) ∧
        (∀ l a b t, (M l a b).coeff t = 0 ∨ ∃ e, (M l a b).coeff t = v e) ∧
        logHeightAff v ≤ C * (1+∑ a, (F a).logHeight) := by
  obtain ⟨N,E,S,C,hC,h⟩ :=
    exists_boundedFrame_projectiveChart_multiplication_lifts (k := k) (σ := σ) (α := α)
      (n := n) B₀ d D hd
  refine ⟨N,E,S,C,hC,?_⟩
  intro I _ M i b hb hzero hsucc F hF hFvan hCenter H g p hi
  obtain ⟨hC,hzero',hsucc'⟩ := gradedPolynomialFrame_compatibility I M b i hzero hsucc
  have hback (P : MvPolynomial α k) :
      p (projectionPullback (projectionFrameInverse b) P) = Ideal.Quotient.mk I.toIdeal P := by
    change Ideal.Quotient.mk _ ((projectionPullback b).comp
      (projectionPullback (projectionFrameInverse b)) P) = _
    rw [(projectionPullback_inverse b).1]
    rfl
  exact h H g p hi (gradedPolynomialFrame_surjective I b) i hC hzero' hsucc' b hb F hF
    (fun a ↦ (hback (F a)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hFvan a)))
    (projectionFrame_center_condition F b M i hzero hsucc hCenter)

end GonalityDensity

#print axioms GonalityDensity.exists_originalProjectiveChart_multiplication_lifts
