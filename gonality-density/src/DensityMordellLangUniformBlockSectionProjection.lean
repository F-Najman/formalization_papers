import DensityMordellLangBlockSectionUniformBudget
import DensityMordellLangBlockWordSpanning
import DensityMordellLangScaledCharpolyWeightedIndex

open scoped ENNReal

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues

universe uCoef

set_option maxHeartbeats 900000

/-- Bounded block lifts project a nonzero section to a bounded polynomial
that retains its weighted order on the chosen chart. The estimates are
uniform in the factors, and any vanishing of the lift scales on that chart
is permissible. -/
theorem exists_uniform_blockSectionProjection
    {k κ : Type*} [Field k] [NumberField k] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (r B₀ E₀ C₀ : ℕ) (hC₀ : 1 ≤ C₀) (A₀ : ℝ) (hA₀ : 0 ≤ A₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K L A F : Type*} {J : Type uCoef}
      [Field K] [Field L] [CommRing A] [IsDomain A] [Field F] [Algebra k F] [Fintype J]
      [Algebra k A] [Algebra (MvPolynomial (Fin r) k) A] [IsScalarTower k (MvPolynomial (Fin r) k) A]
      [Algebra (MvPolynomial (Fin r) k) K] [Algebra (MvPolynomial (Fin r) k) L]
      [Algebra K L] [IsScalarTower (MvPolynomial (Fin r) k) K L] [Module.Finite K L]
      {I σ : κ → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
    let R := MvPolynomial (Fin r) k
    let f := algebraMap R K
    ∀ (ψ : A →ₐ[R] L) (_ : Function.Injective ψ)
      (u : ∀ i, I i → L) (j₀ : ∀ i, I i) (_ : ∀ i, u i (j₀ i) = 1)
      (x : ∀ i, σ i → L)
      (_ : Algebra.adjoin K (Set.range (fun j : Σ i, σ i ↦ x j.1 j.2)) = ⊤)
      (y : Fin r → F) (φ : A →ₐ[k] MvPowerSeries (Fin r) F)
      (_ : ∀ i, φ (algebraMap R A (MvPolynomial.X i)) = MvPowerSeries.C (y i) + MvPowerSeries.X i)
      (rwt : Fin r → ℕ) (t : ℝ≥0∞) (z : A) (_ : z ≠ 0)
      (_ : φ z ∈ weightedJetIdeal (fun i ↦ (rwt i : ℝ≥0∞)⁻¹) t)
      (M : ∀ i, σ i → Matrix (I i) (I i) R) (δ : κ → R) (_ : ∀ i, f (δ i) ≠ 0)
      (_ : ∀ i l j, f (δ i) • (x i l * u i j) = ∑ a, f (M i l a j) • u i a)
      (w : ∀ i, J → List (σ i)) (c : J → k) (d : κ → ℕ) (_ : ∀ i j, (w i j).length = d i)
      (_ : ψ z = ∑ j, f (MvPolynomial.C (c j)) • ∏ i, ((w i j).map (x i)).prod)
      (_ : Fintype.card J ≤ C₀ ^ (1+∑ i, d i))
      (_ : Fintype.card (∀ i, I i) ≤ B₀)
      (block : Fin r → κ) (E : Fin r → ℕ) (_ : ∀ t, E t ≤ E₀)
      (_ : ∀ t i l a b, (M i l a b).degreeOf t ≤ (if i = block t then E t else 0))
      {U : κ → Type uCoef} [∀ i, Finite (U i)] (v : ∀ i, U i → k)
      (_ : ∀ i l a b p, (M i l a b).coeff p = 0 ∨ ∃ u, (M i l a b).coeff p = v i u)
      (S : κ → ℕ) (_ : ∀ i l a b, (M i l a b).support.card ≤ S i)
      (_ : ∀ i, Fintype.card (I i) * S i ≤ C₀)
      (H : κ → ℝ) (_ : ∀ i, 0 ≤ H i)
      (_ : ∀ i, Height.logHeightAff (v i) ≤ A₀ * (1+H i)),
      ∃ P : R, P ≠ 0 ∧ t ≤ MvPolynomial.weightedIndex rwt y (MvPolynomial.map (algebraMap k F) P) ∧
        (∀ j, P.degreeOf j ≤ B₀*E₀*d (block j)) ∧
        P.logHeight ≤ C * (Height.logHeightAff c + ∑ i, (d i + 1) * (1+H i)) := by
  classical
  obtain ⟨C,hC,hHeight⟩ :=
    exists_uniform_blockSectionHeight_budget (k := k) (κ := κ) r B₀ E₀ C₀ hC₀ A₀ hA₀
  refine ⟨C,hC,?_⟩
  intro K L A F J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I σ _ _ R f ψ hψ u j₀ hu x hx y φ hφ
    rwt t z hz hJet M δ hδ hM w c d hw hz_eq hJ hB block E hE hMD U _ v hv S hS hCS H hH hVH
  have hSpan := span_prod_eq_top_of_scaled_block_multiplication x u j₀ hu hx (fun i ↦ f (δ i)) hδ
    (fun i l a b ↦ f (M i l a b)) hM
  obtain ⟨P,hP,hPI,hPD,hPH⟩ :=
    exists_denominatorFree_blockSectionPolynomial ψ hψ
      (weightedJetIdeal (fun i ↦ (rwt i : ℝ≥0∞)⁻¹) t) φ.toRingHom u hSpan x z hz hJet M δ hδ hM
      w c d hw hz_eq block E hMD v hv S hS
  refine ⟨P,hP,le_weightedIndex_of_projected_polynomial_chart_membership y φ hφ rwt P hPI,
    fun j ↦ (hPD j).trans ?_,?_⟩
  · rw [mul_assoc, mul_comm E₀]
    exact Nat.mul_le_mul hB (Nat.mul_le_mul_left _ (hE j))
  · apply hHeight block d E hE _ hJ _ hCS _ hB _ (Height.logHeightAff_nonneg c)
      H (fun i ↦ Height.logHeightAff (v i)) hH (fun i ↦ Height.logHeightAff_nonneg _) hVH
    simpa only [Nat.cast_max, Nat.cast_one] using hPH

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_blockSectionProjection
