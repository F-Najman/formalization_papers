import DensityMordellLangFaithfulNormalizationChart
import DensityMordellLangMultihomogeneousChartEvaluation
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-! # The common generic and rational evaluations of the actual product charts -/

namespace GonalityDensity

open AlgebraicGeometry MvPolynomial Finset Height
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

variable {k α : Type u} [Field k] [CharZero k] [Fintype α]

noncomputable def normalizationChartAlgebra
    (p : ProjectiveSpectrum (homogeneousSubmodule α k)) {m : ℕ}
    (M : Fin (m+1) → α → k) (i : Fin (m+1)) : CommAlgCat.{u} k :=
  let g := gradedPolynomialProjection p.asHomogeneousIdeal M
  let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
  letI : Algebra k (projectionSourceChart g i 1) := (ρ.comp MvPolynomial.C).toAlgebra
  CommAlgCat.of k (projectionSourceChart g i 1)

noncomputable abbrev normalizationOriginalCoord
    (p : ProjectiveSpectrum (homogeneousSubmodule α k)) {m : ℕ}
    (M : Fin (m+1) → α → k) (i : Fin (m+1)) (l : α) : normalizationChartAlgebra p M i :=
  projectionChartReadCone (gradedPolynomialProjection p.asHomogeneousIdeal M) i 1
    (Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal (X l))

set_option backward.isDefEq.respectTransparency false in
/-- Moving a homogeneous calculation from the standard chart at a generic
field representative to any nonempty selected normalization chart gives
the same vanishing test, even if the denominators are different. -/
theorem normalizationChart_standardRatio_zero_iff
    {L : Type u} [Field L] [Algebra k L] (a : α → L) (ha : a ≠ 0)
    (p : ProjectiveSpectrum (homogeneousSubmodule α k))
    (hp : polynomialProjectivePointOver (k:=k) a ha (IsLocalRing.closedPoint L) = p)
    {m : ℕ} (M : Fin (m+1) → α → k) (i : Fin (m+1))
    (hf : gradedPolynomialProjection p.asHomogeneousIdeal M (normalizedProjectionDenominator i 1) ≠ 0)
    (b : L) (hb : b ≠ 0) (R : MvPolynomial α k) {d : ℕ} (hR : R.IsHomogeneous d) :
    aeval (fun j ↦ a j / b) R = 0 ↔
      aeval (normalizationOriginalCoord p M i) R = 0 := by
  have he : (fun j ↦ a j / b) = b⁻¹ • a := by ext j; simp [div_eq_inv_mul]
  rw [he,hR.aeval_smul_of_algebra,smul_eq_mul,mul_eq_zero,or_iff_right (pow_ne_zero d (inv_ne_zero hb))]
  exact ((homogeneousForm_mem_pointPrime_iff a ha hR).symm.trans (by
    rw [hp]
    exact (projectionChart_original_aeval_zero_iff p M i hf R hR).symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The nonempty normalization charts form an integral product whenever
the tensor of the actual generic fields of the factors is integral. -/
theorem isDomain_normalizationChart_product {n : ℕ}
    (L : Fin n → Type u) [∀ i, Field (L i)] [∀ i, Algebra k (L i)]
    (a : ∀ i, α → L i) (ha : ∀ i, a i ≠ 0)
    (p : Fin n → ProjectiveSpectrum (homogeneousSubmodule α k))
    (hp : ∀ i, polynomialProjectivePointOver (k:=k) (a i) (ha i) (IsLocalRing.closedPoint (L i)) = p i)
    (d : Fin n → ℕ) (M : ∀ i, Fin (d i+1) → α → k) (j : ∀ i, Fin (d i+1))
    (hf : ∀ i, gradedPolynomialProjection (p i).asHomogeneousIdeal (M i)
      (normalizedProjectionDenominator (j i) 1) ≠ 0)
    [IsDomain (finFieldTensor k n (fun i ↦ CommAlgCat.of k (L i)))] :
    IsDomain (finFieldTensor k n (fun i ↦ normalizationChartAlgebra (p i) (M i) (j i))) := by
  let A (i : Fin n) := normalizationChartAlgebra (p i) (M i) (j i)
  have aux (i : Fin n) (q : ProjectiveSpectrum (homogeneousSubmodule α k))
      (hq : polynomialProjectivePointOver (k:=k) (a i) (ha i) (IsLocalRing.closedPoint (L i)) = q)
      (hfq : gradedPolynomialProjection q.asHomogeneousIdeal (M i) (normalizedProjectionDenominator (j i) 1) ≠ 0) :
      ∃ φ : normalizationChartAlgebra q (M i) (j i) →ₐ[k] L i, Function.Injective φ := by
    subst q
    obtain ⟨φ,_,hi,_,_⟩ := exists_injective_projectionChart_genericField (a i) (ha i) (M i) (j i) hfq
    exact ⟨φ,hi⟩
  have he (i : Fin n) : ∃ φ : A i →ₐ[k] L i, Function.Injective φ := aux i (p i) (hp i) (hf i)
  choose φ hφ using he
  exact isDomain_finFieldTensor_of_factor_embeddings n A (fun i ↦ CommAlgCat.of k (L i)) φ hφ

omit [CharZero k] in
/-- Rational values of every frame entry are rescaled by a single nonzero
scalar across the whole tuple. This identifies their projective height and
preserves the witness of nonvanishing at the chosen point. -/
theorem finChartTensor_specialized_frame_height {n : ℕ} {ι : Type*} [Finite ι] [NumberField k]
    (A : Fin n → CommAlgCat.{u} k) (φ : ∀ i, A i →ₐ[k] k) (x : ∀ i, α → A i)
    (y : Fin n → α → k) (t : Fin n → k) (ht : ∀ i, t i ≠ 0)
    (hy : ∀ i l, φ i (x i l) = t i * y i l)
    (G : ι → MvPolynomial (Σ _ : Fin n, α) k) (d : Fin n → ℕ)
    (hG : ∀ j i, (G j).IsWeightedHomogeneous (fun q ↦ if q.1 = i then 1 else 0) (d i)) :
    let g (j : ι) := aeval (fun q : Σ _ : Fin n, α ↦ finFieldTensorInclude k n A q.1 (x q.1 q.2)) (G j)
    let pt := finChartTensorLift n A φ
    let v (j : ι) := aeval (fun q : Σ _ : Fin n, α ↦ y q.1 q.2) (G j)
    (∀ j, pt (g j) = (∏ i, t i ^ d i) * v j) ∧
      Height.logHeight (fun j ↦ pt (g j)) = Height.logHeight v ∧
      ((∃ j, pt (g j) ≠ 0) ↔ ∃ j, v j ≠ 0) := by
  classical
  intro g pt v
  let c := ∏ i, t i ^ d i
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ht i)
  have eqv (j : ι) : pt (g j) = c * v j := by
    change pt (aeval _ (G j)) = _
    rw [MvPolynomial.comp_aeval_apply]
    have hym (q : Σ _ : Fin n, α) : pt (finFieldTensorInclude k n A q.1 (x q.1 q.2)) =
        t q.1 * y q.1 q.2 := (finChartTensorLift_include n A φ _ _).trans (hy _ _)
    change aeval (fun q : Σ _ : Fin n, α ↦ pt (finFieldTensorInclude k n A q.1 (x q.1 q.2))) (G j) = _
    simp_rw [hym]
    exact aeval_sigmaBlock_scale y t (G j) d ((sigmaBlockDegree_iff_weightedHomogeneous _ _).mpr (hG j))
  have hv : (fun j ↦ pt (g j)) = c • v := funext eqv
  exact ⟨eqv, hv ▸ Height.logHeight_smul_eq_logHeight v hc, by simp only [eqv,ne_eq,mul_eq_zero, hc,false_or]⟩

end GonalityDensity

#print axioms GonalityDensity.normalizationChart_standardRatio_zero_iff
#print axioms GonalityDensity.isDomain_normalizationChart_product
#print axioms GonalityDensity.finChartTensor_specialized_frame_height
