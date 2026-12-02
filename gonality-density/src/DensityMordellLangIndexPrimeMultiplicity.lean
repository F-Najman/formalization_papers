import DensityMordellLangLocalIndexMultiplicity
import DensityMordellLangResidueCoordinates
import DensityMordellLangTransverseCoordinates

/-! # Weighted multiplicity at any common prime of adjacent index loci -/

namespace GonalityDensity

open Filter IsLocalRing
open scoped ENNReal Nat

/-- Test the index at the actual residue-field coordinates of an affine point. -/
theorem mem_weightedIndexLocus_iff_residueCoordinates {k σ : Type*} [Field k]
    (z : PrimeSpectrum (MvPolynomial σ k)) (r : σ → ℕ) (t : ℝ≥0∞)
    (P : MvPolynomial σ k) :
    z ∈ weightedIndexLocus r t P ↔
      t ≤ MvPolynomial.weightedIndex r (residueCoordinates z.asIdeal)
        (MvPolynomial.map (algebraMap k z.asIdeal.ResidueField) P) := by
  have hz : (⟨coordinateEvaluationPrime (k := k) (residueCoordinates z.asIdeal),
      inferInstance⟩ : PrimeSpectrum (MvPolynomial σ k)) = z :=
    PrimeSpectrum.ext (coordinateEvaluationPrime_residueCoordinates z.asIdeal)
  rw [← evaluationPrime_mem_weightedIndexLocus_iff]
  exact (congrArg (fun x ↦ x ∈ weightedIndexLocus r t P) hz).symm.to_iff

/-- At a minimal prime of the shallow index locus lying in the deeper locus,
choose a transverse slice adapted to a specified flag. The coefficient at
the actual prime height gives the weighted Hilbert–Samuel multiplicity. -/
theorem exists_indexPrimeHilbertSamuelPolynomial_of_flag
    {k σ : Type*} [Field k] [CharZero k] [Finite σ]
    (z : PrimeSpectrum (MvPolynomial σ k))
    (r : σ → ℕ) (hr : ∀ i, 0 < r i) (t : ℝ≥0∞) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial σ k)
    (hShallow : z.asIdeal ∈ (weightedIndexIdeal r t P).minimalPrimes)
    (hDeep : z ∈ weightedIndexLocus r (t + ENNReal.ofReal θ) P)
    (U : ℕ → Set σ) (hU : Monotone U) (N : ℕ) (hN : U N = Set.univ) :
    ∃ B : Set σ,
      AlgebraicIndepOn k (residueCoordinates z.asIdeal) B ∧
      (∀ n ≤ N, ∀ i ∈ U n, IsAlgebraic
        (Algebra.adjoin k (residueCoordinates z.asIdeal '' (B ∩ U n)))
        (residueCoordinates z.asIdeal i)) ∧
      z.asIdeal.height = (Nat.card (Bᶜ : Set σ) : ℕ∞) ∧
      let A := Localization.AtPrime z.asIdeal
      let I := (weightedIndexIdeal r t P).map (algebraMap (MvPolynomial σ k) A)
      letI : Fintype (Bᶜ : Set σ) := Fintype.ofFinite _
      ∃ Q : Polynomial ℝ, Q.natDegree ≤ Nat.card (Bᶜ : Set σ) ∧
        (∀ᶠ n : ℕ in atTop,
          Q.eval (n : ℝ) = ((Module.length A (A ⧸ I ^ (n + 1))).toNat : ℝ)) ∧
        θ ^ Nat.card (Bᶜ : Set σ) / (Nat.card (Bᶜ : Set σ))! *
          (∏ i : (Bᶜ : Set σ), (r i : ℝ)) ≤ Q.coeff (Nat.card (Bᶜ : Set σ)) := by
  let R := MvPolynomial σ k
  let F := z.asIdeal.ResidueField
  let a := residueCoordinates z.asIdeal
  let D := weightedIndexIdeal r t P
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨B, hB, hAlg, hFlag⟩ := exists_residueCoordinates_of_flag z.asIdeal U hU N hN
  have hHeight := height_eq_natCard_compl_of_residueCoordinates z.asIdeal B hB hAlg
  refine ⟨B, hB, hFlag, hHeight, ?_⟩
  let : Fintype (Bᶜ : Set σ) := Fintype.ofFinite _
  let j : (Bᶜ : Set σ) → σ := Subtype.val
  have hInj : Function.Injective j := Subtype.val_injective
  let f : R →+* MvPowerSeries (Bᶜ : Set σ) F := partialFormalTaylor a hInj
  have hf : f.Flat := flat_partialFormalTaylor_of_compl a B hB
  have hpEval : coordinateEvaluationPrime (k := k) a =
      (maximalIdeal (MvPowerSeries (Bᶜ : Set σ) F)).comap f := by
    ext u
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_ne_iff, constantCoeff_partialFormalTaylor]
    rfl
  have hEval : coordinateEvaluationPrime (k := k) a = z.asIdeal :=
    coordinateEvaluationPrime_residueCoordinates z.asIdeal
  have hp : z.asIdeal = (maximalIdeal (MvPowerSeries (Bᶜ : Set σ) F)).comap f :=
    hEval.symm.trans hpEval
  have hMapEval : (coordinateEvaluationPrime (k := k) a).map f =
      maximalIdeal (MvPowerSeries (Bᶜ : Set σ) F) :=
    evaluationPrime_map_partialFormalTaylor_compl a B (fun i _ ↦ hAlg i)
  have hMap : z.asIdeal.map f = maximalIdeal (MvPowerSeries (Bᶜ : Set σ) F) :=
    (congrArg (fun q : Ideal R ↦ q.map f) hEval).symm.trans hMapEval
  have hJet := map_weightedIndexIdeal_partialFormalTaylor_le a hInj r t (ENNReal.ofReal θ) P
    ((mem_weightedIndexLocus_iff_residueCoordinates z r _ P).mp hDeep)
  have h := exists_hilbertSamuelPolynomial_of_flatWeightedSlice D z.asIdeal hShallow f hf hp hMap
    (fun i ↦ r (j i)) (fun i ↦ hr (j i)) θ hθ hJet
  simpa only [Nat.card_eq_fintype_card] using h

end GonalityDensity

#print axioms GonalityDensity.mem_weightedIndexLocus_iff_residueCoordinates
#print axioms GonalityDensity.exists_indexPrimeHilbertSamuelPolynomial_of_flag
