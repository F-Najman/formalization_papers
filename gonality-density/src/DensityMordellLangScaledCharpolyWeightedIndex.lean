import DensityMordellLangScaledCharpolyIndex
import DensityMordellLangWeightedFormalNorm

open scoped ENNReal

namespace GonalityDensity

/-- A scaled multiplication annihilator retains the exact weighted index
of the section at the chosen branch, without assuming the scale is a unit
at that branch. -/
theorem le_weightedIndex_trailingCharpoly_of_formalBranch
    {k F K L A σ I : Type*} [Field k] [Field F] [Algebra k F] [Field K] [Field L]
    [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Algebra (MvPolynomial σ k) K] [Algebra (MvPolynomial σ k) L]
    [Algebra K L] [IsScalarTower (MvPolynomial σ k) K L]
    [Module.Finite K L] [Fintype I] [DecidableEq I]
    (ψ : A →ₐ[MvPolynomial σ k] L) (hψ : Function.Injective ψ)
    (u : I → L) (hu : Submodule.span K (Set.range u) = ⊤)
    (y : σ → F) (φ : A →ₐ[k] MvPowerSeries σ F)
    (hφ : ∀ i, φ (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i)) =
      MvPowerSeries.C (y i) + MvPowerSeries.X i)
    (r : σ → ℕ) {t : ℝ≥0∞}
    (z : A) (hz : z ≠ 0)
    (hJ : φ z ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t)
    (δ : MvPolynomial σ k) (hδ : algebraMap (MvPolynomial σ k) K δ ≠ 0)
    (T : Matrix I I (MvPolynomial σ k))
    (hT : ∀ j, (algebraMap (MvPolynomial σ k) K δ) • (ψ z * u j) =
      ∑ i, algebraMap (MvPolynomial σ k) K (T i j) • u i) :
    T.charpoly.trailingCoeff ≠ 0 ∧ t ≤ MvPolynomial.weightedIndex r y
      (MvPolynomial.map (algebraMap k F) T.charpoly.trailingCoeff) := by
  obtain ⟨hP,hIndex⟩ :=
    trailingCoeff_charpoly_mem_ideal_of_scaled_lift ψ hψ _ φ.toRingHom u hu z hz hJ δ hδ T hT
  refine ⟨hP,le_weightedIndex_of_formalTaylor_mem_weightedJetIdeal y r ?_⟩
  have hc := DFunLike.congr_fun (formalTaylor_eq_comp_of_coordinates y φ hφ)
    T.charpoly.trailingCoeff
  change (formalTaylor y).toRingHom T.charpoly.trailingCoeff ∈ _
  rw [← hc]
  exact hIndex

/-- Compatibility with the chosen base-coordinate Taylor map reads any
chart ideal membership as the corresponding weighted polynomial index. -/
theorem le_weightedIndex_of_projected_polynomial_chart_membership
    {k F A σ : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial σ k) A]
    [IsScalarTower k (MvPolynomial σ k) A]
    (y : σ → F) (φ : A →ₐ[k] MvPowerSeries σ F)
    (hφ : ∀ i, φ (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i)) =
      MvPowerSeries.C (y i) + MvPowerSeries.X i)
    (r : σ → ℕ) {t : ℝ≥0∞}
    (P : MvPolynomial σ k)
    (hP : φ (algebraMap (MvPolynomial σ k) A P) ∈
      weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t) :
    t ≤ MvPolynomial.weightedIndex r y (MvPolynomial.map (algebraMap k F) P) := by
  apply le_weightedIndex_of_formalTaylor_mem_weightedJetIdeal y r
  have hc := DFunLike.congr_fun (formalTaylor_eq_comp_of_coordinates y φ hφ) P
  change (formalTaylor y).toRingHom P ∈ _
  rw [← hc]
  exact hP

end GonalityDensity

#print axioms GonalityDensity.le_weightedIndex_trailingCharpoly_of_formalBranch

#print axioms GonalityDensity.le_weightedIndex_of_projected_polynomial_chart_membership
