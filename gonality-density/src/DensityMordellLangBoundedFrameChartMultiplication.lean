import DensityMordellLangActualProjectiveChartMultiplication
import DensityMordellLangProjectionFrameEquations

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues HomogeneousLocalization
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A bounded integral frame change and the original containing equations
supply bounded multiplication on the normalized selected chart. -/
theorem exists_boundedFrame_projectiveChart_multiplication_lifts
    {k σ ι α : Type u} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ} (B₀ : ℕ) (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    ∃ (N E S : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
      (H : ℕ → Submodule k R) [GradedAlgebra H]
      (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
      (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H)
      (hi : Function.Injective g) (hp : Function.Surjective p)
      (i : Fin (n+1)) (hpC : ∀ a : k, p (MvPolynomial.C a) = g (MvPolynomial.C a))
      (hzero : p (X none) = g (X i))
      (hsucc : ∀ j : Fin n, p (X (some (Sum.inr j))) = g (X (i.succAbove j)))
      (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)),
      (∀ a b', ∃ t : ℕ, t ≤ B₀ ∧ b a b' = (t : k)) →
      ∀ (F : ι → MvPolynomial α k), (∀ a, (F a).IsHomogeneous (d a)) →
      let G := fun a ↦ projectionPullback (projectionFrameInverse b) (F a)
      (∀ a, p (G a) = 0) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun a ↦ MvPolynomial.aeval
          (fun v : Option (σ ⊕ Fin n) => v.elim (0 : MvPolynomial σ k)
            (Sum.elim X (fun _ => 0))) (G a)))).radical →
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
  obtain ⟨C₀,hC₀,hFrame⟩ := exists_uniform_projectionFrame_equation_height
    (k := k) (α := α) (β := Option (σ ⊕ Fin n)) B₀ D
  obtain ⟨N,E,S,C₁,hC₁,hLift⟩ :=
    exists_actualProjectiveChart_multiplication_lifts (k := k) (σ := σ) (n := n) d D hd
  let C := C₁ * (1 + Fintype.card ι * C₀)
  refine ⟨N,E,S,C,by dsimp [C]; positivity,?_⟩
  intro R _ _ _ H _ g p hi hp i hpC hzero hsucc b hb F hF G hVan hCenter P A ρ y x B u V
  have hG (a : ι) : (G a).IsHomogeneous (d a) :=
    projectionPullback_homogeneous (projectionFrameInverse b) (hF a)
  obtain ⟨j₀,δ,M,v,hu,hδ,hM,hMD,hMS,hMV,hV⟩ :=
    hLift H g p hi hp i hpC hzero hsucc G hG hVan hCenter
  refine ⟨j₀,δ,M,v,hu,hδ,hM,hMD,hMS,hMV,hV.trans ?_⟩
  have hGH : (∑ a, (G a).logHeight) ≤ (∑ a, (F a).logHeight) + Fintype.card ι * C₀ := by
    calc
      _ ≤ ∑ a, ((F a).logHeight + C₀) :=
        Finset.sum_le_sum (fun a _ ↦ (hFrame b hb).2 (hF a) (hd a))
      _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
  have hFh : 0 ≤ ∑ a, (F a).logHeight :=
    Finset.sum_nonneg (fun _ _ ↦ MvPolynomial.logHeight_nonneg _)
  dsimp [C]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC₁
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hC₀) hFh]

end GonalityDensity

#print axioms GonalityDensity.exists_boundedFrame_projectiveChart_multiplication_lifts
