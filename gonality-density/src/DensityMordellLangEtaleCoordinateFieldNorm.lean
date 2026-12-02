import DensityMordellLangCoordinateFieldNorm
import DensityMordellLangIndexLocus

/-! # Arithmetic bounds for a section norm on a branched finite projection -/

open Finset MvPolynomial Height Height.AdmissibleAbsValues
open scoped ENNReal

namespace GonalityDensity

set_option backward.isDefEq.respectTransparency false in
/-- A fixed integral coordinate family gives a common norm form and arithmetic budgets.
At a point on an étale neighborhood, a single formal branch supplies the full
index lower bound for the norm, even when the projection ramifies elsewhere. -/
theorem exists_etale_coordinateFieldNorm_with_bounds
    {k F σ K L A A' ι : Type*} [Field k] [CharZero k] [AdmissibleAbsValues k]
    [Field F] [Algebra k F] [Fintype σ] [Fintype ι]
    [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Field K] [Algebra k K] [Algebra (MvPolynomial σ k) K]
    [IsFractionRing (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K]
    [Field L] [Algebra (MvPolynomial σ k) L] [Algebra A L] [Algebra K L]
    [IsFractionRing A L]
    [IsScalarTower (MvPolynomial σ k) A L] [IsScalarTower (MvPolynomial σ k) K L]
    [FiniteDimensional K L]
    [CommRing A'] [Algebra k A'] [Algebra (MvPolynomial σ k) A']
    [IsScalarTower k (MvPolynomial σ k) A'] [Algebra.FormallyEtale (MvPolynomial σ k) A']
    (j : A →ₐ[MvPolynomial σ k] A') (φ : A' →ₐ[k] F)
    (b : ι → A) (hb : ∀ i, IsIntegral (MvPolynomial σ k) (b i)) :
    ∃ (Q : MvPolynomial ι (MvPolynomial σ k)) (E : σ → ℕ) (C : ℝ)
      (τ : A →ₐ[k] MvPowerSeries σ F),
      Q.IsHomogeneous (Module.finrank K L) ∧
      (∀ a, MvPowerSeries.constantCoeff (τ a) = φ (j a)) ∧
      ∀ {U : Type*} [Finite U] (c : U → k) (D : σ → ℕ)
        (P : ι → MvPolynomial σ k),
        c ≠ 0 → (∀ i l, (P i).degreeOf l ≤ D l) →
        (∀ i a, (P i).coeff a = 0 ∨ ∃ u, (P i).coeff a = c u) →
        let v : A := ∑ i, algebraMap (MvPolynomial σ k) A (P i) * b i
        let N := MvPolynomial.eval P Q
        let d := Module.finrank K L
        let x := fun i ↦ φ (algebraMap (MvPolynomial σ k) A' (MvPolynomial.X i))
        v ≠ 0 →
        N ≠ 0 ∧ algebraMap (MvPolynomial σ k) K N = Algebra.norm K (algebraMap A L v) ∧
        (∀ l, N.degreeOf l ≤ E l + d * D l) ∧
        N.logHeight ≤ d * Height.logHeight c + C +
          totalWeight k * d * (∑ l, (D l : ℝ)) * Real.log 2 ∧
        ∀ (r : σ → ℕ) (t : ℝ≥0∞),
          τ v ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t →
          closure ({⟨RingHom.ker (aeval (R := k) x).toRingHom, RingHom.ker_isPrime _⟩} :
            Set (PrimeSpectrum (MvPolynomial σ k))) ⊆ weightedIndexLocus r t N := by
  obtain ⟨Q, hQ, hform⟩ := exists_coordinateFieldNormForm_with_weightedIndex
    (F := F) (K := K) (L := L) b hb
  obtain ⟨E, C, hbounds⟩ := exists_uniform_polynomialFormBounds Q hQ
  obtain ⟨τ', hτ', hcoord'⟩ := exists_etaleFormalExpansion (σ := σ) φ
  let τ := τ'.comp (j.restrictScalars k)
  refine ⟨Q, E, C, τ, hQ, fun a ↦ hτ' (j a), ?_⟩
  intro U hU c D P hc hD hcoeff v N d x hv
  obtain ⟨hnorm, hindex⟩ := hform P
  obtain ⟨hdeg, hheight⟩ := hbounds c D P hc hD hcoeff
  have hn : N ≠ 0 := by
    intro hz
    have hzero := hnorm
    change algebraMap (MvPolynomial σ k) K N = Algebra.norm K (algebraMap A L v) at hzero
    rw [hz, map_zero] at hzero
    apply (Algebra.norm_ne_zero_iff.mpr ?_) hzero.symm
    intro he
    apply hv
    apply IsFractionRing.injective A L
    simpa using he
  refine ⟨hn, hnorm, hdeg, hheight, fun r t ht ↦ ?_⟩
  apply closure_minimal _ (weightedIndexLocus_isClosed r t N)
  apply Set.singleton_subset_iff.mpr
  apply (evaluationPrime_mem_weightedIndexLocus_iff x r t N).mpr
  refine hindex x τ (fun i ↦ ?_) r t ht
  change τ' (j (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i))) = _
  rw [j.commutes]
  exact hcoord' i

end GonalityDensity

#print axioms GonalityDensity.exists_etale_coordinateFieldNorm_with_bounds
