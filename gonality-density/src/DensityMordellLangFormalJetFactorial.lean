import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Ring

/-!
# Multivariate Taylor coefficients and the factorial denominator

A word of successive partial derivations gives a multi-index and the
product of its coordinate factorials. Its ratio to the factorial of
the total order is the multinomial coefficient.
-/

open Finset Finsupp

namespace GonalityDensity

noncomputable section

variable {σ F : Type*} [CommRing F]

/-- Count each coordinate direction in the given word. -/
def derivativeMultiIndex : List σ → σ →₀ ℕ
  | [] => 0
  | i :: w => Finsupp.single i 1 + derivativeMultiIndex w

theorem degree_derivativeMultiIndex (w : List σ) : (derivativeMultiIndex w).degree = w.length := by
  induction w with
  | nil => simp [derivativeMultiIndex]
  | cons i w ih => simp [derivativeMultiIndex, ih, Nat.add_comm]

theorem derivativeMultiIndex_ne_zero {w : List σ} (hw : w ≠ []) : derivativeMultiIndex w ≠ 0 := by
  intro h
  have hdeg := degree_derivativeMultiIndex w
  rw [h, map_zero] at hdeg
  exact hw (List.length_eq_zero_iff.mp hdeg.symm)

private theorem derivativeMultiIndex_append (w z : List σ) :
    derivativeMultiIndex (w ++ z) = derivativeMultiIndex w + derivativeMultiIndex z := by
  induction w with
  | nil => simp [derivativeMultiIndex]
  | cons i w ih => simp [derivativeMultiIndex, ih, add_assoc]

private theorem derivativeMultiIndex_replicate (i : σ) (n : ℕ) :
    derivativeMultiIndex (List.replicate n i) = Finsupp.single i n := by
  induction n with
  | zero => simp [derivativeMultiIndex]
  | succ n ih =>
    rw [List.replicate_succ, derivativeMultiIndex, ih, ← Finsupp.single_add]
    congr 1
    omega

/-- Every multi-index is realized by a finite word of partial derivatives. -/
theorem exists_derivativeMultiIndex_eq (d : σ →₀ ℕ) : ∃ w : List σ, derivativeMultiIndex w = d := by
  classical
  have h (s : Finset σ) : ∃ w : List σ,
      derivativeMultiIndex w = ∑ i ∈ s, Finsupp.single i (d i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp [derivativeMultiIndex]⟩
    | insert i s hi ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨List.replicate (d i) i ++ w, by
        rw [derivativeMultiIndex_append, derivativeMultiIndex_replicate, hw, Finset.sum_insert hi]⟩
  obtain ⟨w, hw⟩ := h d.support
  exact ⟨w, hw.trans d.sum_single⟩

private def derivativeCoefficientFactor : (σ →₀ ℕ) → List σ → ℕ
  | _, [] => 1
  | m, i :: w => (m i + 1) * derivativeCoefficientFactor (m + single i 1) w

private theorem coeff_formalDerivativeWord_general (f : MvPowerSeries σ F)
    (w : List σ) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (w.foldr (fun i z => MvPowerSeries.pderiv i z) f) =
      MvPowerSeries.coeff (m + derivativeMultiIndex w) f * (derivativeCoefficientFactor m w : F) := by
  induction w generalizing m with
  | nil => simp [derivativeMultiIndex, derivativeCoefficientFactor]
  | cons i w ih =>
    rw [List.foldr_cons, MvPowerSeries.coeff_pderiv, ih, derivativeCoefficientFactor,
      derivativeMultiIndex, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← add_assoc]
    ring

variable [Fintype σ]

private theorem prod_factorial_add_single (m : σ →₀ ℕ) (i : σ) :
    (∏ j : σ, ((m + (single i 1 : σ →₀ ℕ)) j).factorial) =
      (m i + 1) * ∏ j : σ, (m j).factorial := by
  classical
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => (m j).factorial) (mem_univ i)]
  have h (j : σ) (hj : j ∈ (univ : Finset σ).erase i) :
      ((m + (single i 1 : σ →₀ ℕ)) j).factorial = (m j).factorial := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
  rw [Finset.prod_congr rfl h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ac_rfl

private theorem derivativeCoefficientFactor_mul_factorial (w : List σ) (m : σ →₀ ℕ) :
    derivativeCoefficientFactor m w * (∏ i : σ, (m i).factorial) =
      ∏ i : σ, ((m + derivativeMultiIndex w) i).factorial := by
  induction w generalizing m with
  | nil => simp [derivativeMultiIndex, derivativeCoefficientFactor]
  | cons i w ih =>
    rw [derivativeCoefficientFactor]
    calc
      _ = derivativeCoefficientFactor (m + single i 1) w *
          ((m i + 1) * ∏ j : σ, (m j).factorial) := by ac_rfl
      _ = _ := by rw [← prod_factorial_add_single m i, ih, derivativeMultiIndex, ← add_assoc]

/-- A mixed ordinary derivative at the origin is the corresponding
formal coefficient multiplied by the product of the factorials. -/
theorem constantCoeff_formalDerivativeWord (f : MvPowerSeries σ F) (w : List σ) :
    MvPowerSeries.constantCoeff (w.foldr (fun i z => MvPowerSeries.pderiv i z) f) =
      MvPowerSeries.coeff (derivativeMultiIndex w) f *
        ((∏ i : σ, ((derivativeMultiIndex w) i).factorial : ℕ) : F) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_formalDerivativeWord_general, zero_add]
  have h := derivativeCoefficientFactor_mul_factorial w 0
  simpa using congrArg (fun n : ℕ => MvPowerSeries.coeff (derivativeMultiIndex w) f * (n : F)) h

/-- Bounding multinomial coefficients by the total number of words
controls the change from a total factorial to coordinate factorials. -/
theorem factorial_degree_le_prod_factorial_card_pow (a : σ →₀ ℕ) :
    a.degree.factorial ≤ (∏ i : σ, (a i).factorial) * Fintype.card σ ^ a.degree := by
  classical
  have ha : ⇑a ∈ Finset.piAntidiag (univ : Finset σ) a.degree := by
    simp [Finsupp.degree_eq_sum]
  have hSum := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset σ) (fun _ => (1 : ℕ)) a.degree
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow, prod_const_one, Nat.cast_id] at hSum
  have h := Finset.single_le_sum (f := Nat.multinomial (univ : Finset σ)) (fun _ _ => Nat.zero_le _) ha
  rw [← hSum] at h
  have hSpec := Nat.multinomial_spec (univ : Finset σ) (⇑a)
  rw [← Finsupp.degree_eq_sum] at hSpec
  rw [← hSpec]
  exact Nat.mul_le_mul_left _ h

end
end GonalityDensity

#print axioms GonalityDensity.constantCoeff_formalDerivativeWord
#print axioms GonalityDensity.factorial_degree_le_prod_factorial_card_pow
#print axioms GonalityDensity.exists_derivativeMultiIndex_eq
