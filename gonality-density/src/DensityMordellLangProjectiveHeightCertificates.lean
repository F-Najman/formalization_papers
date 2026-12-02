import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Coordinate height estimates on a projective zero locus

Basepoint-freeness on the geometric zero locus produces, by the
Nullstellensatz and homogeneous projection, the identities needed for
both upper and lower logarithmic height estimates.
-/

open MvPolynomial
open TauCeti

namespace GonalityDensity

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L ι μ : Type*} [Field K] [Field L] [Algebra K L]
variable [Finite ι] [Fintype μ] [IsAlgClosed L]

/-- A homogeneous family with no common projective zero on the geometric zero
locus of an ideal admits uniform homogeneous coordinate-power identities modulo
the ideal. All certificate coefficients lie in the original field. -/
theorem exists_homogeneousHeightCertificates
    (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K))
    (d : ℕ) (p : μ → MvPolynomial ι K) (hp : ∀ j, (p j).IsHomogeneous d)
    (hNoBasepoint : ∀ x : ι → L, x ∈ zeroLocus L I →
      (∀ j, aeval x (p j) = 0) → x = 0) :
    ∃ (M : ℕ) (q : ι × μ → MvPolynomial ι K),
      (∀ a, (q a).IsHomogeneous M) ∧
      ∀ i, X i ^ (M + d) - ∑ j, q (i, j) * p j ∈ I := by
  classical
  let := Fintype.ofFinite ι
  let J := I ⊔ Ideal.span (Set.range p)
  have hRad (i : ι) : X i ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    intro x hx
    have hZero := hNoBasepoint x (fun q hq => hx q (Ideal.mem_sup_left hq))
      (fun j => hx (p j) (Ideal.mem_sup_right (Ideal.mem_span_range_self (x := j))))
    rw [aeval_X, hZero, Pi.zero_apply]
  choose n hn using fun i : ι => Ideal.mem_radical_iff.mp (hRad i)
  let N := max d (Finset.univ.sup n)
  have hdN : d ≤ N := le_max_left _ _
  have hnN (i : ι) : n i ≤ N :=
    (Finset.le_sup (s := Finset.univ) (f := n) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hPow (i : ι) : X i ^ N ∈ J := by
    have h := J.mul_mem_left (X i ^ (N - n i)) (hn i)
    rwa [← pow_add, Nat.sub_add_cancel (hnN i)] at h
  have hCoefficients (i : ι) :
      ∃ u : μ → MvPolynomial ι K, X i ^ N - ∑ j, u j * p j ∈ I := by
    obtain ⟨f, hf, g, hg, heq⟩ := Submodule.mem_sup.mp (hPow i)
    obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
    refine ⟨u, ?_⟩
    rw [hu, ← heq, add_sub_cancel_right]
    exact hf
  choose u hu using hCoefficients
  let M := N - d
  let q : ι × μ → MvPolynomial ι K := fun a => homogeneousComponent M (u a.1 a.2)
  refine ⟨M, q, fun a => homogeneousComponent_isHomogeneous _ _, fun i => ?_⟩
  have hN : M + d = N := Nat.sub_add_cancel hdN
  have h := homogeneousComponent_mem_of_mem hI (hu i) N
  rw [map_sub, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow (R := K) i N)] at h
  simp_rw [fun j => (hp j).homogeneousComponent_mul_right (u i j) N, if_pos hdN] at h
  rw [hN]
  exact h

variable [Height.AdmissibleAbsValues K]

/-- A degree-`d` homogeneous coordinate formula with no geometric basepoint
scales logarithmic projective height by `d` up to one bounded error on the
entire zero locus. -/
theorem exists_abs_logHeight_eval_sub_le_on_zeroLocus
    (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K))
    (d : ℕ) (p : μ → MvPolynomial ι K) (hp : ∀ j, (p j).IsHomogeneous d)
    (hNoBasepoint : ∀ x : ι → L, x ∈ zeroLocus L I →
      (∀ j, aeval x (p j) = 0) → x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → K, x ∈ zeroLocus K I →
      |Height.logHeight (fun j => eval x (p j)) - (d : ℝ) * Height.logHeight x| ≤ C := by
  obtain ⟨M, q, hq, hqRel⟩ := exists_homogeneousHeightCertificates I hI d p hp hNoBasepoint
  obtain ⟨C₁, hUpper⟩ := Height.logHeight_eval_le' hp
  obtain ⟨C₂, hLower⟩ := Height.logHeight_eval_ge' (N := d) hq
  refine ⟨max 0 (max C₁ (-C₂)), le_max_left _ _, fun x hx => ?_⟩
  have hRel (i : ι) : (∑ j, eval x (q (i, j)) * eval x (p j)) = (x i) ^ (M + d) := by
    have h := hx _ (hqRel i)
    change aeval x (X i ^ (M + d) - ∑ j, q (i, j) * p j) = 0 at h
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, sub_eq_zero] at h
    simpa only [aeval_eq_eval] using h.symm
  have hLo := hLower p hRel
  have hHi := hUpper x
  have h₁ : C₁ ≤ max 0 (max C₁ (-C₂)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : -C₂ ≤ max 0 (max C₁ (-C₂)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact abs_le.mpr ⟨by linarith only [hLo, h₂], by linarith only [hHi, h₁]⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_homogeneousHeightCertificates
#print axioms GonalityDensity.exists_abs_logHeight_eval_sub_le_on_zeroLocus
