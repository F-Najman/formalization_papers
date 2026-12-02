import DensityMordellLangFormalNumeratorFrame
import DensityMordellLangLocalizedWeightedJetGap
import DensityMordellLangFiniteTensorFractionDomain

/-! # A nonzero high-index numerator from a compatible frame on the actual product -/

open Finset MvPolynomial Height AdmissibleAbsValues
open CategoryTheory
open scoped ENNReal

namespace GonalityDensity

universe u v w

variable {k : Type u} [Field k] {n : ℕ} (A : Fin n → CommAlgCat.{u} k)
    {σ : Fin n → Type v} {η : Fin n → Type w}

noncomputable def chartProductTaylor (τ : ∀ i, A i →ₐ[k] MvPowerSeries (σ i) k) :
    finFieldTensor k n A →ₐ[k] MvPowerSeries (Σ i, σ i) k :=
  finChartTensorLift n A (fun i ↦ (MvPowerSeries.rename (Function.Embedding.sigmaMk i)).comp (τ i))

theorem chartProductTaylor_constantCoeff (φ : ∀ i, A i →ₐ[k] k)
    (τ : ∀ i, A i →ₐ[k] MvPowerSeries (σ i) k)
    (hτ : ∀ i x, MvPowerSeries.constantCoeff (τ i x) = φ i x) (x : finFieldTensor k n A) :
    MvPowerSeries.constantCoeff (chartProductTaylor A τ x) = finChartTensorLift n A φ x := by
  let c : MvPowerSeries (Σ i, σ i) k →ₐ[k] k :=
    { MvPowerSeries.constantCoeff with commutes' := fun a ↦ MvPowerSeries.constantCoeff_C a }
  let f := c.comp (chartProductTaylor A τ)
  let g := finChartTensorLift n A φ
  have he : f.equalizer g = ⊤ := by
    apply eq_top_of_finFieldTensorInclude_mem
    intro i a
    change MvPowerSeries.constantCoeff (finChartTensorLift n A _ (finFieldTensorInclude k n A i a)) =
      finChartTensorLift n A φ (finFieldTensorInclude k n A i a)
    simp only [finChartTensorLift_include,AlgHom.comp_apply,MvPowerSeries.constantCoeff_rename,hτ]
  change x ∈ f.equalizer g
  rw [he]
  trivial

theorem chartProductTaylor_aeval
    (τ : ∀ i, A i →ₐ[k] MvPowerSeries (σ i) k) (y : ∀ i, η i → A i)
    (Q : MvPolynomial (Σ i, η i) k) :
    chartProductTaylor A τ (aeval (fun j : Σ i, η i ↦ finFieldTensorInclude k n A j.1 (y j.1 j.2)) Q) =
      aeval (blockEtaleFormalCoordinate τ y) Q := by
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun z ↦ aeval z Q)
  funext j
  exact finChartTensorLift_include n A _ j.1 (y j.1 j.2)

variable [NumberField k] {J : Type u} [Finite J] [IsDomain (finFieldTensor k n A)]
  [∀ i, Fintype (σ i)] [∀ i, Fintype (η i)]
  [∀ i, Algebra (MvPolynomial (σ i) k) (A i)]
  [∀ i, IsScalarTower k (MvPolynomial (σ i) k) (A i)]

set_option backward.isDefEq.respectTransparency false in
/-- A frame with large value at the rational point gives an actual numerator
nonzero in the product coordinate ring whose Taylor expansion has high index.
No coefficients of a local trivialization need to be estimated. -/
theorem exists_nonzero_chart_numerator_of_frame_gap
    (φ : ∀ i, A i →ₐ[k] k) (τ : ∀ i, A i →ₐ[k] MvPowerSeries (σ i) k)
    (hτ₀ : ∀ i a, MvPowerSeries.constantCoeff (τ i a) = φ i a)
    (hτX : ∀ i (j : σ i), τ i (etaleCoordinate (k := k) j) =
      MvPowerSeries.C (φ i (etaleCoordinate (k := k) j)) + MvPowerSeries.X j)
    (y : ∀ i, η i → A i) (P : ∀ i, η i → MvPolynomial (Option (σ i)) k)
    (hP : ∀ i j, aeval (fun l ↦ l.elim (y i j) (etaleCoordinate (k := k))) (P i j) = 0)
    (hR : ∀ i j, φ i (aeval (fun l ↦ l.elim (y i j) (etaleCoordinate (k := k)))
      (pderiv none (P i j))) ≠ 0)
    (v : ∀ i, A i) (hv : ∀ i, φ i (v i) ≠ 0)
    (hEt : ∀ i, Algebra.FormallyEtale (MvPolynomial (σ i) k) (Localization.Away (v i)))
    (D S : Fin n → ℕ) (hD : ∀ i j, (P i j).totalDegree ≤ D i)
    (hS : ∀ i j, (P i j).support.card ≤ S i)
    (R : Fin n → ℕ) (Q : J → MvPolynomial (Σ i, η i) k)
    (hQ : ∀ j, ∀ m ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst m i ≤ R i)
    (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) (degree : ℕ) (hDegree : 0 < degree)
    (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (g : J → finFieldTensor k n A) :
    let u j := aeval (fun b : Σ i, η i ↦ finFieldTensorInclude k n A b.1 (y b.1 b.2)) (Q j)
    let pt := finChartTensorLift n A φ
    (∀ i j, u i * g j = u j * g i) → (∃ i, u i ≠ 0) → (∃ i, pt (g i) ≠ 0) →
    (let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
     let x (j : Σ i, η i) := φ j.1 (y j.1 j.2)
     let K (i : Fin n) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
     let E (i : Fin n) := 2 * (D i + 2)
     totalWeight k * (((Fintype.card (Σ i, η i) + Fintype.card (Σ i, σ i)) *
         (∑ i, R i) + ∑ i, degree * (a i)^2 : ℕ) : ℝ) * Real.log 2 +
       logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // j.1 = i} ↦ x j.val)) +
       t * (∑ i, (↑(degree * (a i)^2) : ℝ) *
         (totalWeight k * Real.log (K i) + E i * logHeightAff (etaleJetHeightInput (φ i) (y i) (P i)))) <
       Height.logHeight (fun j ↦ pt (g j))) →
    ∃ j, u j ≠ 0 ∧ chartProductTaylor A τ (u j) ∈
      weightedJetIdeal (fun i ↦ (↑(degree * (a i.1)^2) : ℝ≥0∞)⁻¹) (ENNReal.ofReal t) := by
  intro u pt hCross hu hg hGap
  obtain ⟨j,hj⟩ := hg
  have hc := chartProductTaylor_constantCoeff A φ τ hτ₀
  obtain ⟨huj,G,hG,hGH⟩ := exists_formal_frame_for_selected_numerator
    (chartProductTaylor A τ) u g hCross hu j ((hc (g j)).symm ▸ hj)
  refine ⟨j,huj,mem_weightedJetIdeal_of_localized_chart_height_gap φ τ hτ₀ hτX y P hP hR v hv
    hEt D S hD hS R Q hQ a ha degree hDegree t ht ht₁ _ G
    (fun l ↦ (hG l).trans (chartProductTaylor_aeval A τ y (Q l))) ?_⟩
  rw [hGH]
  simpa only [hc] using hGap

end GonalityDensity

#print axioms GonalityDensity.exists_nonzero_chart_numerator_of_frame_gap
