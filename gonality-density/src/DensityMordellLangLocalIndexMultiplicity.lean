import DensityMordellLangLocalIndexLength
import DensityMordellLangFormalHilbertSamuelMultiplicity
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Maps

/-! # The weighted multiplicity bound at a minimal prime of the index locus -/

namespace GonalityDensity

open Filter IsLocalRing
open scoped ENNReal Nat

/-- Transfer the formal weighted Hilbert–Samuel bound through a flat slice at
a minimal prime whose extension is the formal maximal ideal. -/
theorem exists_hilbertSamuelPolynomial_of_flatWeightedSlice
    {R F τ : Type*} [CommRing R] [Field F] [Fintype τ]
    (D p : Ideal R) [p.IsPrime] (hMin : p ∈ D.minimalPrimes)
    (taylorMap : R →+* MvPowerSeries τ F) (hFlat : taylorMap.Flat)
    (hp : p = (maximalIdeal (MvPowerSeries τ F)).comap taylorMap)
    (hMap : p.map taylorMap = maximalIdeal (MvPowerSeries τ F))
    (r : τ → ℕ) (hr : ∀ i, 0 < r i) (θ : ℝ) (hθ : 0 < θ)
    (hJet : D.map taylorMap ≤ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ)) :
    let A := Localization.AtPrime p
    let I := D.map (algebraMap R A)
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ Fintype.card τ ∧
      (∀ᶠ n : ℕ in atTop,
        Q.eval (n : ℝ) = ((Module.length A (A ⧸ I ^ (n + 1))).toNat : ℝ)) ∧
      θ ^ Fintype.card τ / (Fintype.card τ)! * (∏ i : τ, (r i : ℝ)) ≤ Q.coeff (Fintype.card τ) := by
  let S := MvPowerSeries τ F
  let A := Localization.AtPrime p
  have hunit (u : p.primeCompl) : IsUnit (taylorMap (u : R)) := by
    by_contra hh
    have hmem : (u : R) ∈ (maximalIdeal S).comap taylorMap :=
      (mem_maximalIdeal (taylorMap (u : R))).mpr (mem_nonunits_iff.mpr hh)
    exact u.2 ((congrArg (fun q : Ideal R ↦ (u : R) ∈ q) hp).mpr hmem)
  let f : A →+* S := IsLocalization.lift hunit
  have hf : f.comp (algebraMap R A) = taylorMap := IsLocalization.lift_comp hunit
  have hRad : (D.map taylorMap).radical = maximalIdeal S := by
    have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes A p D hMin
    calc
      (D.map taylorMap).radical = (((D.map (algebraMap R A)).radical).map f).radical := by
        rw [Ideal.radical_map_radical, Ideal.map_map, hf]
      _ = maximalIdeal S := by
        rw [h, Ideal.map_map, hf, hMap, (maximalIdeal.isMaximal S).isPrime.radical]
  obtain ⟨Q, hd, hQ, hlow⟩ :=
    exists_weightedHilbertSamuelPolynomial r hr θ hθ (D.map taylorMap) hRad hJet
  refine ⟨Q, hd, ?_, hlow⟩
  filter_upwards [hQ] with n hn
  have h := length_quotient_atPrime_eq_length_quotient_map taylorMap hFlat p hp hMap (D ^ (n + 1))
  rw [Ideal.map_pow, Ideal.map_pow] at h
  change _ = ((Module.length A (A ⧸ D.map (algebraMap R A) ^ (n + 1))).toNat : ℝ)
  rw [h]
  exact hn

/-- At a minimal prime of the shallower derivative ideal in the deeper index
locus, the local Hilbert–Samuel polynomial has degree at most the dimension
of the transverse slice and its normalized coefficient is bounded below. -/
theorem exists_localIndexHilbertSamuelPolynomial
    {k F τ η : Type*} [Field k] [Field F] [CharZero F] [Algebra k F] [Fintype τ]
    (a : τ ⊕ η → F) (hInd : AlgebraicIndependent k (a ∘ (Sum.inr : η → τ ⊕ η)))
    (hAlg : ∀ i : τ, IsAlgebraic
      (Algebra.adjoin k (Set.range (a ∘ (Sum.inr : η → τ ⊕ η)))) (a (Sum.inl i)))
    (r : (τ ⊕ η) → ℕ) (hr : ∀ i : τ, 0 < r (Sum.inl i))
    (t : ℝ≥0∞) (θ : ℝ) (hθ : 0 < θ) (P : MvPolynomial (τ ⊕ η) k)
    (ha : t + ENNReal.ofReal θ ≤
      MvPolynomial.weightedIndex r a (MvPolynomial.map (algebraMap k F) P))
    (hMin : coordinateEvaluationPrime a ∈ (weightedIndexIdeal r t P).minimalPrimes) :
    let A := Localization.AtPrime (coordinateEvaluationPrime (k := k) a)
    let I := (weightedIndexIdeal r t P).map (algebraMap (MvPolynomial (τ ⊕ η) k) A)
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ Fintype.card τ ∧
      (∀ᶠ n : ℕ in atTop,
        Q.eval (n : ℝ) = ((Module.length A (A ⧸ I ^ (n + 1))).toNat : ℝ)) ∧
      θ ^ Fintype.card τ / (Fintype.card τ)! * (∏ i : τ, (r (Sum.inl i) : ℝ)) ≤
        Q.coeff (Fintype.card τ) := by
  let taylorMap := partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective
  have hp : coordinateEvaluationPrime (k := k) a =
      (maximalIdeal (MvPowerSeries τ F)).comap taylorMap := by
    ext x
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_ne_iff, constantCoeff_partialFormalTaylor]
    rfl
  exact exists_hilbertSamuelPolynomial_of_flatWeightedSlice _ _ hMin taylorMap
    (flat_partialFormalTaylor_sum a hInd) hp
    (evaluationPrime_map_partialFormalTaylor_eq_maximalIdeal a hAlg)
    (fun i ↦ r (Sum.inl i)) hr θ hθ
    (map_weightedIndexIdeal_partialFormalTaylor_le a Sum.inl_injective r t (ENNReal.ofReal θ) P ha)

end GonalityDensity

#print axioms GonalityDensity.exists_hilbertSamuelPolynomial_of_flatWeightedSlice
#print axioms GonalityDensity.exists_localIndexHilbertSamuelPolynomial
