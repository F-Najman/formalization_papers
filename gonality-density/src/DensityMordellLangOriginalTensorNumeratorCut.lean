import DensityMordellLangNormalizedTensorPolynomialCut
import DensityMordellLangOriginalChartPolynomialBudget

namespace GonalityDensity

open MvPolynomial Finset Matrix Height
open scoped ENNReal
universe u

variable {k : Type u} [Field k] [NumberField k]

/-- A nonzero high-index original numerator on the actual tensor of
normalized charts gives a proper original factor cut with the ray degree
removed from its weighted height. -/
theorem exists_originalTensorNumerator_cut
    {m N : ℕ} (r : Fin (m+1) → ℕ) (σ γ : Fin (m+1) → Type u)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)] [∀ i, DecidableEq (σ i)]
    [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    (index : Fin N ≃ (Σ i, Fin (r i)))
    (B B₀ E₀ C₀ : ℕ) (hC₀ : 1 ≤ C₀) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
    (Cword θ : ℝ) (hCword : 0 ≤ Cword) (hθ : 0 < θ) :
    ∃ Bcut : ℝ, 0 < Bcut ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ (A : Fin (m+1) → CommAlgCat.{u} k) [IsDomain (finFieldTensor k (m+1) A)]
      (f : ∀ i, MvPolynomial (Fin (r i)) k →ₐ[k] A i),
      (∀ i, (f i).toRingHom.Finite) → (∀ i, Function.Injective (f i)) →
    ∀ (x : ∀ i, Option (γ i ⊕ Fin (r i)) → A i), (∀ i, x i none = 1) → (∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤) →
    ∀ (frame : ∀ i, Fin (r i+1) → σ i → ℕ), (∀ i l j, frame i l j ≤ B) →
    ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
    (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
      (projectionPullback (fun j l ↦ (frame i j l : k))))) →
    ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → k),
    (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (frame i l a : k)) (j i)) ≠ 0) →
    ∀ (τ : ∀ i, A i →ₐ[k] MvPowerSeries (Fin (r i)) k),
    (∀ i l, τ i (f i (MvPolynomial.X l)) =
      MvPowerSeries.C (factorParameterChartCoordinates (k := k) (frame i) (j i) (y i) l) +
        MvPowerSeries.X l) →
    ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
    (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ)/a i.succ) →
    ∀ D : ℕ, 0 < D →
    let w := fun i : Fin (m+1) ↦ D*(a i)^2
    ∀ {I : Fin (m+1) → Type u} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
    ∀ (u : ∀ i, I i → A i) (j₀ : ∀ i, I i), (∀ i, u i (j₀ i) = 1) →
    Fintype.card (∀ i, I i) ≤ B₀ →
    ∀ (δ : ∀ i, MvPolynomial (Fin (r i)) k), (∀ i, δ i ≠ 0) →
    ∀ (M : ∀ i, Option (γ i ⊕ Fin (r i)) → Matrix (I i) (I i) (MvPolynomial (Fin (r i)) k)),
      (∀ i l j, f i (δ i) * (x i l * u i j) = ∑ t, f i (M i l t j) * u i t) →
      (∀ i l a b t, (M i l a b).degreeOf t ≤ E₀) →
    ∀ {V : Fin (m+1) → Type u} [∀ i, Finite (V i)] (v : ∀ i, V i → k),
      (∀ i l a b t, (M i l a b).coeff t = 0 ∨ ∃ e, (M i l a b).coeff t = v i e) →
    ∀ (S₀ : Fin (m+1) → ℕ), (∀ i l a b, (M i l a b).support.card ≤ S₀ i) →
      (∀ i, Fintype.card (I i) * S₀ i ≤ C₀) →
    ∀ (H : Fin (m+1) → ℝ), (∀ i, 0 ≤ H i) → (∀ i, logHeightAff (v i) ≤ A₀*(1+H i)) →
    ∀ (b : ∀ i, Module.Basis (Option (γ i ⊕ Fin (r i))) k (σ i → k)),
      (∀ i j l, ∃ t : ℕ, t ≤ B ∧ b i j l = (t : k)) →
    ∀ (orig : ∀ i, σ i → A i),
      (∀ i l, orig i l = MvPolynomial.aeval (fun t ↦ x i (some t)) (originalProjectionAffineForm (b i) l)) →
    ∀ {J : Type u} [Finite J] (Q : J → MvPolynomial (Σ i, σ i) k),
      (∀ j, ∀ t ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst t i ≤ w i) →
      (∃ o : Σ j : J, (Q j).support, (Q o.1).coeff o.2 = 1) →
    let W := ∑ i, (a i : ℝ)^2*(1+H i)
    Height.logHeight (fun o : Σ j : J, (Q j).support ↦ (Q o.1).coeff o.2) ≤ Cword*D*W →
    (∃ j : J, let z := MvPolynomial.aeval (fun t : Σ i, σ i ↦
      finFieldTensorInclude k (m+1) A t.1 (orig t.1 t.2)) (Q j)
      z ≠ 0 ∧ chartProductTaylor A τ z ∈
        weightedJetIdeal (fun i ↦ (w i.1 : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ)) →
    ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ Bcut ∧ (a i : ℝ)^2*T.logHeight ≤ Bcut*W := by
  obtain ⟨V,hV,hBudget⟩ := exists_uniform_originalChartPolynomial_budget (k := k)
    σ γ r B Cword hCword
  obtain ⟨Bcut,hBcut,C,hC,h⟩ := exists_denominatorFree_normalizedTensorCut_of_polynomial (k := k)
    r σ (η := fun i ↦ γ i ⊕ Fin (r i)) index B B₀ E₀ C₀ hC₀ A₀ hA₀ V θ hV hθ
  refine ⟨Bcut,hBcut,C,hC,?_⟩
  intro A _ f hf hfi x hUnit hx frame hframe p _ hp j y hy τ hτ a ha hgap D hD w
    I _ _ u j₀ hu hB δ hδ M hM hMD V' _ v hv S₀ hS₀ hCS H hH hVH b hb orig hOrig J _ Q hQ hNorm W hQH hHigh
  obtain ⟨l,hz,hJet⟩ := hHigh
  obtain ⟨hP,hPH,hEval⟩ := hBudget b hb A (fun i t ↦ x i (some t)) orig hOrig Q a D H hH hQ hNorm hQH l
  exact h A f hf hfi x hUnit hx frame hframe p hp j y hy τ hτ a ha hgap D hD
    u j₀ hu hB δ hδ M hM hMD v hv S₀ hS₀ hCS H hH hVH
    (originalChartNumerator b (Q l)) hP hPH (hEval.symm ▸ hz) (hEval.symm ▸ hJet)

end GonalityDensity

#print axioms GonalityDensity.exists_originalTensorNumerator_cut
