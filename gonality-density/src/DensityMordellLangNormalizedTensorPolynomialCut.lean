import DensityMordellLangDenominatorFreeNormalizedTensorCut
import DensityMordellLangPaddedNormalizedWords

namespace GonalityDensity

open MvPolynomial Finset Matrix Height
open scoped ENNReal
universe u

variable {k : Type u} [Field k] [NumberField k]

/-- A high-index sparse polynomial numerator on the actual normalized
product gives an original proper cut, with padding handled internally. -/
theorem exists_denominatorFree_normalizedTensorCut_of_polynomial
    {m N : ℕ} (r : Fin (m+1) → ℕ) (σ : Fin (m+1) → Type u)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)] {η : Fin (m+1) → Type u} [∀ i, Fintype (η i)]
    (index : Fin N ≃ (Σ i, Fin (r i)))
    (B B₀ E₀ C₀ : ℕ) (hC₀ : 1 ≤ C₀) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
    (Cword θ : ℝ) (hCword : 0 ≤ Cword) (hθ : 0 < θ) :
    ∃ Bcut : ℝ, 0 < Bcut ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ (A : Fin (m+1) → CommAlgCat.{u} k) [IsDomain (finFieldTensor k (m+1) A)]
      (f : ∀ i, MvPolynomial (Fin (r i)) k →ₐ[k] A i),
      (∀ i, (f i).toRingHom.Finite) → (∀ i, Function.Injective (f i)) →
    ∀ (x : ∀ i, Option (η i) → A i), (∀ i, x i none = 1) → (∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤) →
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
    ∀ (M : ∀ i, Option (η i) → Matrix (I i) (I i) (MvPolynomial (Fin (r i)) k)),
      (∀ i l j, f i (δ i) * (x i l * u i j) = ∑ t, f i (M i l t j) * u i t) →
      (∀ i l a b t, (M i l a b).degreeOf t ≤ E₀) →
    ∀ {V : Fin (m+1) → Type u} [∀ i, Finite (V i)] (v : ∀ i, V i → k),
      (∀ i l a b t, (M i l a b).coeff t = 0 ∨ ∃ e, (M i l a b).coeff t = v i e) →
    ∀ (S₀ : Fin (m+1) → ℕ), (∀ i l a b, (M i l a b).support.card ≤ S₀ i) →
      (∀ i, Fintype.card (I i) * S₀ i ≤ C₀) →
    ∀ (H : Fin (m+1) → ℝ), (∀ i, 0 ≤ H i) → (∀ i, logHeightAff (v i) ≤ A₀*(1+H i)) →
    ∀ P : MvPolynomial (Σ i, η i) k,
      (∀ t ∈ P.support, ∀ i, monomialBlockDegree Sigma.fst t i ≤ w i) →
    let W := ∑ i, (a i : ℝ)^2*(1+H i)
    logHeightAff (fun t : P.support ↦ P.coeff t.val) ≤ Cword*D*W →
    let z := MvPolynomial.aeval (fun t : Σ i, η i ↦
      finFieldTensorInclude k (m+1) A t.1 (x t.1 (some t.2))) P
    z ≠ 0 →
    chartProductTaylor A τ z ∈ weightedJetIdeal (fun i ↦ (w i.1 : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ) →
    ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ Bcut ∧ (a i : ℝ)^2*T.logHeight ≤ Bcut*W := by
  classical
  let q := univ.sup (fun i : Fin (m+1) ↦ Fintype.card (η i))
  let C₀' := max C₀ (2^q)
  obtain ⟨Bcut,hBcut,C,hC,h⟩ := exists_denominatorFree_normalizedTensorCut (k := k)
    r σ (η := fun i ↦ Option (η i)) index B B₀ E₀ C₀' (hC₀.trans (le_max_left _ _)) A₀ hA₀ Cword θ hCword hθ
  refine ⟨Bcut,hBcut,C,hC,?_⟩
  intro A _ f hf hfi x hUnit hx frame hframe p _ hp j y hy τ hτ a ha hgap D hD w
    I _ _ u j₀ hu hB δ hδ M hM hMD V _ v hv S₀ hS₀ hCS H hH hVH P hP W hCW z hz hJet
  let xf (i : Fin (m+1)) (l : Option (η i)) := finFieldTensorInclude k (m+1) A i (x i l)
  have hxf (i : Fin (m+1)) : xf i none = 1 := by simp [xf,hUnit]
  obtain ⟨word,hw,hJ,hzword⟩ := exists_padded_normalized_words xf hxf P w hP q
    (fun i ↦ le_sup (f := fun i : Fin (m+1) ↦ Fintype.card (η i)) (mem_univ i))
  have hJ' : Fintype.card P.support ≤ C₀'^(1+∑ i, w i) :=
    hJ.trans ((Nat.pow_le_pow_left (le_max_right C₀ (2^q)) _).trans
      (Nat.pow_le_pow_right (hC₀.trans (le_max_left _ _)) (by omega)))
  exact h A f hf hfi x hx frame hframe p hp j y hy τ hτ a ha hgap D hD
    u j₀ hu hB δ hδ M hM hMD v hv S₀ hS₀ (fun i ↦ (hCS i).trans (le_max_left _ _)) H hH hVH
    word (fun t : P.support ↦ P.coeff t.val) hw hJ' hCW z hz hzword hJet

end GonalityDensity

#print axioms GonalityDensity.exists_denominatorFree_normalizedTensorCut_of_polynomial
