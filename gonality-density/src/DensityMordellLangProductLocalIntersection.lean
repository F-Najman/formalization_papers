import DensityMordellLangProductTheoremLocal
import DensityMordellLangParameterMultiplicity

/-! # From weighted index to the length of a local intersection -/

namespace GonalityDensity

open TopologicalSpace
open scoped ENNReal

/-- The common prime supplied by high index gives the same block weight lower
bound for the length of every finite local intersection cut out by a
codimension-sized family of actual derivative-ideal elements. -/
theorem exists_commonIndexPrime_with_localIntersectionLength
    {k σ : Type*} [Field k] [CharZero k] [Finite σ] {m : ℕ}
    (b : σ → Fin m) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    (θ : ℝ) (hθ : 0 < θ) {P : MvPolynomial σ k} (hP : P ≠ 0)
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial σ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial σ k))) ⊆
      weightedIndexLocus (w ∘ b) (((Nat.card σ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ) P) :
    ∃ (t : ℝ≥0∞) (z : PrimeSpectrum (MvPolynomial σ k)),
      0 < t ∧ (W : Set (PrimeSpectrum (MvPolynomial σ k))) ⊆ closure {z} ∧
      closure ({z} : Set (PrimeSpectrum (MvPolynomial σ k))) ≠ Set.univ ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) t P).minimalPrimes ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) (t + ENNReal.ofReal θ) P).minimalPrimes ∧
      let d := z.asIdeal.height.toNat
      let R := MvPolynomial σ k
      let A := Localization.AtPrime z.asIdeal
      ∀ (g : Fin d → R), (∀ i, g i ∈ weightedIndexIdeal (w ∘ b) t P) →
        let J := Ideal.span (Set.range ((algebraMap R A) ∘ g))
        Module.length A (A ⧸ J) ≠ ⊤ →
        θ ^ d * (∏ j : Fin m, (w j : ℝ) ^
          ((coordinateContraction z.asIdeal (coordinateBlockPrefix b ((j : ℕ) + 1))).height.toNat -
            (coordinateContraction z.asIdeal (coordinateBlockPrefix b (j : ℕ))).height.toNat)) ≤
          ((Module.length A (A ⧸ J)).toNat : ℝ) := by
  obtain ⟨t, z, Q, ht, hSub, hProp, hMin, hDeepMin, hDegree, hQ, hLower⟩ :=
    exists_commonIndexPrime_with_blockMultiplicity b w hw θ hθ hP W hW
  refine ⟨t, z, ht, hSub, hProp, hMin, hDeepMin, ?_⟩
  intro d R A g hg J hFin
  let I := (weightedIndexIdeal (w ∘ b) t P).map (algebraMap R A)
  have hGen (i : Fin d) : (algebraMap R A) (g i) ∈ J :=
    Ideal.subset_span (Set.mem_range_self i)
  have hJI : J ≤ I := Ideal.span_le.mpr (by
    rintro x ⟨i, rfl⟩
    exact Ideal.mem_map_of_mem _ (hg i))
  have hUpper := factorial_mul_coeff_hilbertSamuel_le_length I J
    ((algebraMap R A) ∘ g) hGen le_rfl hJI hFin Q (by rw [Fintype.card_fin]; exact hDegree.le) hQ
  rw [Fintype.card_fin] at hUpper
  exact hLower.trans hUpper

end GonalityDensity

#print axioms GonalityDensity.exists_commonIndexPrime_with_localIntersectionLength
