import DensityMordellLangAuxiliarySection
import DensityMordellLangIndexLocus

/-! # A bounded auxiliary polynomial vanishing to weighted order at arithmetic tuples -/

open Finset MvPolynomial Module NumberField TauCeti
open scoped ENNReal

namespace GonalityDensity

noncomputable section

variable {σ m K F : Type*} [Fintype σ] [Fintype m] [Field K] [NumberField K]
  [Field F] [NumberField F] [Algebra K F]

/-- The monomial exponents of the coordinatewise degree box. -/
def weightedAuxiliaryBox (r : σ → ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact univ.image fun d : (∀ i, Fin (r i + 1)) =>
    Finsupp.equivFunOnFinite.symm (fun i => (d i : ℕ))

@[simp]
theorem mem_weightedAuxiliaryBox (r : σ → ℕ) (d : σ →₀ ℕ) :
    d ∈ weightedAuxiliaryBox r ↔ ∀ i, d i ≤ r i := by
  classical
  simp only [weightedAuxiliaryBox, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨e, rfl⟩ i
    exact Nat.le_of_lt_succ (e i).isLt
  · intro hd
    refine ⟨fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩, ?_⟩
    ext i
    rfl

theorem card_weightedAuxiliaryBox (r : σ → ℕ) :
    (weightedAuxiliaryBox r).card = ∏ i, (r i + 1) := by
  classical
  unfold weightedAuxiliaryBox
  rw [card_image_of_injective]
  · simp [Fintype.card_pi]
  · intro e f hef
    funext i
    exact Fin.ext (DFunLike.congr_fun hef i)

open Classical in
/-- Derivatives in the degree box of order strictly below the threshold. -/
def weightedAuxiliaryJets (r : σ → ℕ) (t : ℝ≥0∞) : Finset (σ →₀ ℕ) :=
  (weightedAuxiliaryBox r).filter (fun d => (∑ i ∈ d.support, (d i : ℝ≥0∞) / r i) < t)

def weightedAuxiliaryJetMatrix (r : σ → ℕ) (t : ℝ≥0∞) (a : m → σ → F) :
    Matrix (m × weightedAuxiliaryJets r t) (weightedAuxiliaryBox r) F :=
  polynomialJetMatrix (weightedAuxiliaryBox r) (fun u => a u.1) (fun u => u.2.val)

/-- A positive dimension surplus in the coefficient system produces one integral
auxiliary polynomial vanishing along the closures of all the tuple primes. -/
theorem exists_small_polynomial_with_weighted_index_loci
    (r : σ → ℕ) (t : ℝ≥0∞) (a : m → σ → F)
    (hRows : finrank K F * (Fintype.card m * (weightedAuxiliaryJets r t).card) <
      ∏ i, (r i + 1)) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ r i) ∧
      (∀ s, IsIntegral ℤ (P.coeff s)) ∧
      (∀ j, closure ({⟨RingHom.ker (aeval (R := K) (a j)).toRingHom,
        RingHom.ker_isPrime _⟩} : Set (PrimeSpectrum (MvPolynomial σ K))) ⊆
          weightedIndexLocus r t P) ∧
      P.logHeight ≤ siegelNumberFieldTerm K +
        (∑ u, arakelovLogHeight (weightedAuxiliaryJetMatrix r t a u)) /
          ((∏ i, (r i + 1)) - finrank K F *
            (Fintype.card m * (weightedAuxiliaryJets r t).card) : ℕ) := by
  classical
  let S := weightedAuxiliaryBox r
  let J := weightedAuxiliaryJets r t
  let A := weightedAuxiliaryJetMatrix r t a
  have hRows' : finrank K F * Fintype.card (m × J) < Fintype.card S := by
    simpa [S, J, Fintype.card_prod, card_weightedAuxiliaryBox] using hRows
  obtain ⟨P, hP, hSupp, hInt, hZero, hHeight⟩ :=
    exists_small_polynomial_of_relative_system (K := K) S A hRows'
  have hDeg (i : σ) : P.degreeOf i ≤ r i :=
    degreeOf_le_iff.mpr (fun d hd => (mem_weightedAuxiliaryBox r d).mp (hSupp hd) i)
  refine ⟨P, hP, hDeg, ?_, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ S
    · exact hInt ⟨s, hs⟩
    · rw [notMem_support_iff.mp fun h => hs (hSupp h)]
      exact isIntegral_zero
  · intro j
    apply closure_minimal _ (weightedIndexLocus_isClosed r t P)
    refine Set.singleton_subset_iff.mpr ((evaluationPrime_mem_weightedIndexLocus_iff
      (a j) r t P).mpr ((le_weightedIndex_iff _ _ _ _).mpr ?_))
    intro d hd
    by_cases h : d ∈ S
    · have hJ : d ∈ J := Finset.mem_filter.mpr ⟨h, hd⟩
      rw [eval_hasseDeriv_eq_mulVec_polynomialJetMatrix S
        (fun u : m × J => a u.1) (fun u => u.2.val) P hSupp (j, ⟨d, hJ⟩)]
      exact congrFun hZero (j, ⟨d, hJ⟩)
    · obtain ⟨i, hi⟩ : ∃ i, r i < d i := by
        simpa [S, mem_weightedAuxiliaryBox, not_forall, not_le] using h
      rw [hasseDeriv_eq_zero_of_degreeOf_lt
        ((degreeOf_map_le (algebraMap K F) P i).trans_lt ((hDeg i).trans_lt hi)), map_zero]
  · simpa [A, S, J, Fintype.card_prod, card_weightedAuxiliaryBox] using hHeight

end
end GonalityDensity

#print axioms GonalityDensity.exists_small_polynomial_with_weighted_index_loci
