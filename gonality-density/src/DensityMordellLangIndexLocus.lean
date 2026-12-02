import DensityMordellLangCommonComponent
import TauCeti.RingTheory.MvPolynomial.WeightedIndex
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Closed loci defined by weighted Hasse derivatives -/

open Finset MvPolynomial TopologicalSpace
open scoped ENNReal

namespace GonalityDensity

variable {k σ : Type*} [Field k]

/-- Derivatives whose reciprocal-weighted order is strictly below the threshold. -/
def weightedDerivativeSet (r : σ → ℕ) (t : ℝ≥0∞) (P : MvPolynomial σ k) :
    Set (MvPolynomial σ k) :=
  {Q | ∃ d : σ →₀ ℕ, (∑ j ∈ d.support, (d j : ℝ≥0∞) / (r j : ℝ≥0∞)) < t ∧
    Q = MvPolynomial.hasseDeriv d P}

/-- The closed index locus in the prime spectrum of the polynomial ring. -/
noncomputable def weightedIndexLocus (r : σ → ℕ) (t : ℝ≥0∞) (P : MvPolynomial σ k) :
    Set (PrimeSpectrum (MvPolynomial σ k)) :=
  PrimeSpectrum.zeroLocus (weightedDerivativeSet r t P)

theorem weightedIndexLocus_isClosed (r : σ → ℕ) (t : ℝ≥0∞) (P : MvPolynomial σ k) :
    IsClosed (weightedIndexLocus r t P) :=
  PrimeSpectrum.isClosed_zeroLocus _

theorem weightedIndexLocus_anti (r : σ → ℕ) (P : MvPolynomial σ k) :
    Antitone (fun t ↦ weightedIndexLocus r t P) := by
  intro t u htu
  apply PrimeSpectrum.zeroLocus_anti_mono
  rintro Q ⟨d, hd, rfl⟩
  exact ⟨d, hd.trans_le htu, rfl⟩

/-- Evaluation at any extension-field point tests exactly the original weighted index. -/
theorem evaluationPrime_mem_weightedIndexLocus_iff {F : Type*} [Field F] [Algebra k F]
    (a : σ → F) (r : σ → ℕ) (t : ℝ≥0∞) (P : MvPolynomial σ k) :
    (⟨RingHom.ker (MvPolynomial.aeval a).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (MvPolynomial σ k)) ∈ weightedIndexLocus r t P ↔
      t ≤ MvPolynomial.weightedIndex r a (MvPolynomial.map (algebraMap k F) P) := by
  rw [weightedIndexLocus, PrimeSpectrum.mem_zeroLocus, MvPolynomial.le_weightedIndex_iff]
  have h (d : σ →₀ ℕ) :
      MvPolynomial.eval a (MvPolynomial.hasseDeriv d (MvPolynomial.map (algebraMap k F) P)) =
        MvPolynomial.aeval a (MvPolynomial.hasseDeriv d P) := by
    rw [MvPolynomial.hasseDeriv_map, MvPolynomial.aeval_def, MvPolynomial.eval_map]
  constructor
  · intro he d hd
    rw [h]
    exact he ⟨d, hd, rfl⟩
  · intro ht Q hQ
    obtain ⟨d, hd, rfl⟩ := hQ
    exact (h d).symm.trans (ht d hd)

/-- Positive index forces the original polynomial to vanish. -/
theorem weightedIndexLocus_ne_univ (r : σ → ℕ) {t : ℝ≥0∞} (ht : 0 < t)
    {P : MvPolynomial σ k} (hP : P ≠ 0) :
    weightedIndexLocus r t P ≠ Set.univ := by
  have hIn : P ∈ weightedDerivativeSet r t P := ⟨0, by simpa using ht, by simp⟩
  intro he
  let p : PrimeSpectrum (MvPolynomial σ k) := ⟨⊥, Ideal.isPrime_bot⟩
  have hp : p ∈ weightedIndexLocus r t P := he ▸ Set.mem_univ p
  exact hP (Ideal.mem_bot.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hp hIn))

/-- An irreducible subset of the high-index locus sits in a proper common component
of two positive-index loci separated by one threshold step. -/
theorem exists_commonComponent_weightedIndexLocus [Finite σ]
    (r : σ → ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) {P : MvPolynomial σ k} (hP : P ≠ 0)
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial σ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial σ k))) ⊆
      weightedIndexLocus r (((Nat.card σ + 2 : ℕ) : ℝ≥0∞) * ε) P) :
    ∃ t : ℝ≥0∞, 0 < t ∧ ∃ C : IrreducibleCloseds (PrimeSpectrum (MvPolynomial σ k)),
      W ≤ C ∧ (C : Set (PrimeSpectrum (MvPolynomial σ k))) ≠ Set.univ ∧
      IsComponentOf C (weightedIndexLocus r t P) ∧
      IsComponentOf C (weightedIndexLocus r (t + ε) P) := by
  let D := Nat.card σ
  let step (n : ℕ) : ℝ≥0∞ := ((D + 2 - n : ℕ) : ℝ≥0∞) * ε
  let Z (n : ℕ) := weightedIndexLocus r (step n) P
  have hd : topologicalKrullDim (PrimeSpectrum (MvPolynomial σ k)) ≤ D := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add]
  have hz : Monotone Z := by
    intro a b hab
    apply weightedIndexLocus_anti
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left hab (D + 2)) zero_le
  obtain ⟨n, hn, C, hWC, hC, hC'⟩ :=
    exists_componentOf_successive_of_dimension D hd Z hz (fun _ ↦ weightedIndexLocus_isClosed _ _ _) W hW
  have hpos : 0 < step (n + 1) := ENNReal.mul_pos
    (by exact_mod_cast (show D + 2 - (n + 1) ≠ 0 by omega)) hε.ne'
  have hstep : step n = step (n + 1) + ε := by
    dsimp [step]
    rw [show D + 2 - n = D + 2 - (n + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  refine ⟨step (n + 1), hpos, C, hWC, fun he ↦ ?_, hC', ?_⟩
  · apply weightedIndexLocus_ne_univ r hpos hP
    exact Set.eq_univ_of_univ_subset (he ▸ hC'.1)
  · exact hstep ▸ hC

end GonalityDensity

#print axioms GonalityDensity.evaluationPrime_mem_weightedIndexLocus_iff
#print axioms GonalityDensity.exists_commonComponent_weightedIndexLocus
