import DensityMordellLangPolynomialFormBounds
import DensityMordellLangWeightedFieldNorm

/-! # Uniform bounds for the coordinate norm polynomial -/

namespace GonalityDensity

open Finset MvPolynomial Height AdmissibleAbsValues
open scoped ENNReal

variable {k σ ι : Type*} [Field k] [AdmissibleAbsValues k] [Fintype σ] [Fintype ι]

/-- The fixed form determines the degree offsets and coefficient-height constant.
Only the input degree bounds and the joint input coefficient height vary. -/
theorem exists_uniform_polynomialFormBounds {d : ℕ}
    (Q : MvPolynomial ι (MvPolynomial σ k)) (hQ : Q.IsHomogeneous d) :
    ∃ E : σ → ℕ, ∃ C : ℝ, ∀ {U : Type*} [Finite U] (x : U → k) (D : σ → ℕ)
      (P : ι → MvPolynomial σ k),
      x ≠ 0 → (∀ i j, (P i).degreeOf j ≤ D j) →
      (∀ i a, (P i).coeff a = 0 ∨ ∃ u, (P i).coeff a = x u) →
      (∀ j, (MvPolynomial.eval P Q).degreeOf j ≤ E j + d * D j) ∧
      (MvPolynomial.eval P Q).logHeight ≤ d * Height.logHeight x + C +
        totalWeight k * d * (∑ j, (D j : ℝ)) * Real.log 2 := by
  classical
  let E (j : σ) := Q.support.sup fun μ ↦ (Q.coeff μ).degreeOf j
  let A := max 1 #Q.support
  let S := max 1 (Q.support.sup fun μ ↦ #(Q.coeff μ).support)
  let V := Option (Σ μ : Q.support, (Q.coeff μ).support)
  let y : V → k := fun o ↦ o.elim 1 (fun μa ↦ (Q.coeff μa.1).coeff μa.2)
  let C := Height.logHeight y + totalWeight k * Real.log ((A : ℝ) * S)
  refine ⟨E, C, fun x D P hx hP hxC ↦ ?_⟩
  constructor
  · intro j
    exact degreeOf_eval_polynomialForm_le Q P hQ j (fun i ↦ hP i j)
      (fun μ hμ ↦ le_sup (f := fun μ ↦ (Q.coeff μ).degreeOf j) hμ)
  let B := 2 ^ (∑ j, D j)
  have hA : 1 ≤ A := le_max_left _ _
  have hS : 1 ≤ S := le_max_left _ _
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have hy : y ≠ 0 := Function.ne_iff.mpr ⟨none, one_ne_zero⟩
  have hyC (μ : ι →₀ ℕ) (a : σ →₀ ℕ) :
      (Q.coeff μ).coeff a = 0 ∨ ∃ v, (Q.coeff μ).coeff a = y v := by
    by_cases hμ : μ ∈ Q.support
    · by_cases ha : a ∈ (Q.coeff μ).support
      · exact Or.inr ⟨some ⟨⟨μ, hμ⟩, ⟨a, ha⟩⟩, rfl⟩
      · exact Or.inl (notMem_support_iff.mp ha)
    · exact Or.inl (by simp [notMem_support_iff.mp hμ])
  have hcardP (i : ι) : #(P i).support ≤ B :=
    (card_support_le_two_pow (P i)).trans (Nat.pow_le_pow_right (by decide)
      (Finset.sum_le_sum fun j _ ↦ hP i j))
  have h := logHeight_eval_polynomialForm_le Q P hQ x y hx hy hxC hyC hB hS hA
    (le_max_right _ _) hcardP (fun μ hμ ↦ (le_sup (f := fun μ ↦ #(Q.coeff μ).support) hμ).trans
      (le_max_right _ _))
  have hAS : (0 : ℝ) < (A : ℝ) * S := by
    exact mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt hA)) (by exact_mod_cast (Nat.zero_lt_of_lt hS))
  have hBp : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt hB)
  rw [Real.log_mul hAS.ne' (pow_pos hBp d).ne', Real.log_pow,
    show Real.log (B : ℝ) = (∑ j, (D j : ℝ)) * Real.log 2 by
      rw [show (B : ℝ) = (2 : ℝ) ^ (∑ j, D j) by simp [B], Real.log_pow, Nat.cast_sum]] at h
  unfold C
  exact h.trans_eq (by ring)

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_polynomialFormBounds
