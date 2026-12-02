import DensityMordellLangIndexPrimeMultiplicity

/-! # The generic prime of a common component of index loci -/

namespace GonalityDensity

open Filter TopologicalSpace
open scoped ENNReal

/-- A common component in an affine spectrum is the closure of a prime
minimal over the defining ideal. -/
theorem exists_genericPrime_of_isComponentOf
    {R : Type*} [CommRing R] (D : Ideal R)
    (C : IrreducibleCloseds (PrimeSpectrum R))
    (hC : IsComponentOf C (PrimeSpectrum.zeroLocus (D : Set R))) :
    ∃ z : PrimeSpectrum R, z.asIdeal ∈ D.minimalPrimes ∧
      closure ({z} : Set (PrimeSpectrum R)) = C := by
  let z : PrimeSpectrum R := ⟨PrimeSpectrum.vanishingIdeal (C : Set (PrimeSpectrum R)),
    PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp C.isIrreducible⟩
  have hz : closure ({z} : Set (PrimeSpectrum R)) = C := by
    rw [PrimeSpectrum.closure_singleton]
    exact (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans C.isClosed.closure_eq
  refine ⟨z, ⟨⟨z.isPrime, (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).mp hC.1⟩,
    ?_⟩, hz⟩
  intro q hq hqz
  let w : PrimeSpectrum R := ⟨q, hq.1⟩
  let W : IrreducibleCloseds (PrimeSpectrum R) :=
    ⟨closure ({w} : Set (PrimeSpectrum R)), isIrreducible_singleton.closure, isClosed_closure⟩
  have hW : (W : Set (PrimeSpectrum R)) ⊆ PrimeSpectrum.zeroLocus (D : Set R) := by
    change closure ({w} : Set (PrimeSpectrum R)) ⊆ _
    rw [PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_anti_mono_ideal hq.2
  have hCW : C ≤ W := by
    change (C : Set (PrimeSpectrum R)) ⊆ closure ({w} : Set (PrimeSpectrum R))
    rw [← hz, PrimeSpectrum.closure_singleton, PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_anti_mono_ideal hqz
  have hWC : W ≤ C := hC.2 hW hCW
  have hw : w ∈ closure ({z} : Set (PrimeSpectrum R)) :=
    hz.symm ▸ hWC (subset_closure (Set.mem_singleton w))
  exact (PrimeSpectrum.le_iff_mem_closure z w).mpr hw

/-- An irreducible subset of sufficiently high index is contained in a proper
common component with its generic prime minimal over both derivative ideals. -/
theorem exists_commonPrime_weightedIndexLocus
    {k σ : Type*} [Field k] [Finite σ]
    (r : σ → ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) {P : MvPolynomial σ k} (hP : P ≠ 0)
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial σ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial σ k))) ⊆
      weightedIndexLocus r (((Nat.card σ + 2 : ℕ) : ℝ≥0∞) * ε) P) :
    ∃ (t : ℝ≥0∞) (z : PrimeSpectrum (MvPolynomial σ k)),
      0 < t ∧
      (W : Set (PrimeSpectrum (MvPolynomial σ k))) ⊆ closure {z} ∧
      closure ({z} : Set (PrimeSpectrum (MvPolynomial σ k))) ≠ Set.univ ∧
      z.asIdeal ∈ (weightedIndexIdeal r t P).minimalPrimes ∧
      z.asIdeal ∈ (weightedIndexIdeal r (t + ε) P).minimalPrimes ∧
      z ∈ weightedIndexLocus r (t + ε) P := by
  have eqLocus (s : ℝ≥0∞) : PrimeSpectrum.zeroLocus
      (weightedIndexIdeal r s P : Set (MvPolynomial σ k)) = weightedIndexLocus r s P :=
    PrimeSpectrum.zeroLocus_span _
  obtain ⟨t, ht, C, hWC, hCu, hCs, hCd⟩ :=
    exists_commonComponent_weightedIndexLocus r hε hP W hW
  obtain ⟨z, hzs, hz⟩ := exists_genericPrime_of_isComponentOf (weightedIndexIdeal r t P) C
    ((eqLocus t).symm ▸ hCs)
  obtain ⟨z', hzd, hz'⟩ := exists_genericPrime_of_isComponentOf (weightedIndexIdeal r (t + ε) P) C
    ((eqLocus (t + ε)).symm ▸ hCd)
  have hzz' : z = z' := by
    refine le_antisymm ((PrimeSpectrum.le_iff_mem_closure _ _).mpr ?_)
      ((PrimeSpectrum.le_iff_mem_closure _ _).mpr ?_)
    · rw [hz, ← hz']; exact subset_closure (Set.mem_singleton _)
    · rw [hz', ← hz]; exact subset_closure (Set.mem_singleton _)
  subst z'
  exact ⟨t, z, ht, hz.symm ▸ hWC, hz ▸ hCu, hzs, hzd,
    hCd.1 (hz ▸ subset_closure (Set.mem_singleton z))⟩

end GonalityDensity

#print axioms GonalityDensity.exists_genericPrime_of_isComponentOf
#print axioms GonalityDensity.exists_commonPrime_weightedIndexLocus
