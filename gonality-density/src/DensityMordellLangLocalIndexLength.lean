import DensityMordellLangFlatCoordinateSlice
import DensityMordellLangCoordinateSliceEquations
import DensityMordellLangCoordinateSliceLength
import DensityMordellLangWeightedJetLength
import TauCeti.RingTheory.MvPowerSeries.Ideal

/-! # Lower bounds for the local lengths of actual derivative ideals -/

namespace GonalityDensity

open MvPolynomial IsLocalRing
open scoped ENNReal

/-- The kernel of the evaluation homomorphism at a field-valued point. -/
noncomputable def coordinateEvaluationPrime {k F σ : Type*} [Field k] [Field F] [Algebra k F]
    (a : σ → F) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (MvPolynomial.aeval (R := k) a).toRingHom

instance {k F σ : Type*} [Field k] [Field F] [Algebra k F] (a : σ → F) :
    (coordinateEvaluationPrime (k := k) a).IsPrime :=
  RingHom.ker_isPrime _

/-- Independent coordinates are held constant and each remaining algebraic
coordinate supplies its own formal parameter. These parameters generate the
extension of the evaluation prime and identify all the localized lengths. -/
theorem evaluationPrime_map_partialFormalTaylor_eq_maximalIdeal
    {k F τ η : Type*} [Field k] [Field F] [CharZero F] [Algebra k F] [Finite τ]
    (a : τ ⊕ η → F)
    (ha : ∀ i : τ, IsAlgebraic
      (Algebra.adjoin k (Set.range (a ∘ (Sum.inr : η → τ ⊕ η)))) (a (Sum.inl i))) :
    let p := coordinateEvaluationPrime (k := k) a
    let φ := partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective
    p.map φ = maximalIdeal (MvPowerSeries τ F) := by
  classical
  let p := coordinateEvaluationPrime (k := k) a
  let φ := partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective
  have hp : p = (maximalIdeal (MvPowerSeries τ F)).comap φ := by
    ext x
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_ne_iff, constantCoeff_partialFormalTaylor]
    rfl
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr hp.le) ?_
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨g, hg, u, hu, hφ⟩ := exists_partialFormalTaylor_eq_X_mul_unit (k := k) a i (ha i)
  have hgMem : g ∈ p := hg
  have hMem := Ideal.mem_map_of_mem φ hgMem
  rw [hφ] at hMem
  obtain ⟨v, rfl⟩ := hu
  simpa [mul_assoc] using Ideal.mul_mem_right (↑v⁻¹ : MvPowerSeries τ F) _ hMem

/-- At a point in the deeper index locus, the quotient of the actual local
polynomial ring by a power of the shallower derivative ideal has at least as
many composition factors as there are monomials below the dilated threshold. -/
theorem localIndexIdeal_length_pow_ge_lowWeightExponent
    {k F τ η : Type*} [Field k] [Field F] [CharZero F] [Algebra k F] [Fintype τ]
    (a : τ ⊕ η → F) (hInd : AlgebraicIndependent k (a ∘ (Sum.inr : η → τ ⊕ η)))
    (hAlg : ∀ i : τ, IsAlgebraic
      (Algebra.adjoin k (Set.range (a ∘ (Sum.inr : η → τ ⊕ η)))) (a (Sum.inl i)))
    (r : (τ ⊕ η) → ℕ) (t ε : ℝ≥0∞) (P : MvPolynomial (τ ⊕ η) k)
    (ha : t + ε ≤ MvPolynomial.weightedIndex r a (MvPolynomial.map (algebraMap k F) P))
    (n : ℕ) [Fintype (LowWeightExponent (fun i : τ ↦ (r (Sum.inl i) : ℝ≥0∞)⁻¹) (n • ε))] :
    let p := coordinateEvaluationPrime (k := k) a
    (Fintype.card (LowWeightExponent (fun i : τ ↦ (r (Sum.inl i) : ℝ≥0∞)⁻¹) (n • ε)) : ℕ∞) ≤
      Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸
        (weightedIndexIdeal r t P).map (algebraMap (MvPolynomial (τ ⊕ η) k) (Localization.AtPrime p)) ^ n) := by
  let p := coordinateEvaluationPrime (k := k) a
  let A := Localization.AtPrime p
  let φ := partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective
  have hp : p = (maximalIdeal (MvPowerSeries τ F)).comap φ := by
    ext x
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_ne_iff, constantCoeff_partialFormalTaylor]
    rfl
  have hmap : p.map φ = maximalIdeal (MvPowerSeries τ F) :=
    evaluationPrime_map_partialFormalTaylor_eq_maximalIdeal a hAlg
  have hφ : φ.Flat := flat_partialFormalTaylor_sum a hInd
  have hLength := length_quotient_atPrime_eq_length_quotient_map φ hφ p hp hmap
    (weightedIndexIdeal r t P ^ n)
  rw [Ideal.map_pow, Ideal.map_pow] at hLength
  change _ ≤ Module.length A (A ⧸ (weightedIndexIdeal r t P).map
    (algebraMap (MvPolynomial (τ ⊕ η) k) A) ^ n)
  rw [hLength]
  exact card_lowWeightExponent_le_length_pow_quotient _
    (map_weightedIndexIdeal_partialFormalTaylor_le a Sum.inl_injective r t ε P ha) n

end GonalityDensity

#print axioms GonalityDensity.evaluationPrime_map_partialFormalTaylor_eq_maximalIdeal
#print axioms GonalityDensity.localIndexIdeal_length_pow_ge_lowWeightExponent
