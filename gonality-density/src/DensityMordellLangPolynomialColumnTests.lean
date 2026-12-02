import DensityMordellLangWeightedTensorMatrix
import TauCeti.NumberTheory.Height.Matrix

/-! # Height and exactness of finite polynomial compatibility equations -/

namespace GonalityDensity

open Matrix Finset Height AdmissibleAbsValues TauCeti

variable {k α β γ : Type*} [Field k] [NumberField k] [Fintype α] [Fintype β]

/-- Passing from monomials to specified polynomial columns adds the joint
coefficient height of the given linear combinations and a logarithmic
term for the number of terms in each combination. -/
theorem arakelovLogHeight_composedRow_le
    (A : Matrix γ α k) (P : Matrix α β k) (l : γ) :
    arakelovLogHeight ((A*P).row l) ≤
      (Module.finrank ℚ k : ℝ)/2*Real.log (Nat.card β) +
      (totalWeight k * Real.log (Nat.card α) + logHeightAff (A.row l) + P.logHeight) := by
  let row : Matrix Unit α k := fun _ j ↦ A l j
  have H := Matrix.logHeight_mul_le row P
  have ha : row.logHeight = logHeight (A.row l) := by
    rw [Matrix.logHeight_def]
    exact Height.logHeight_comp_equiv (Equiv.punitProd α) (A.row l)
  have hb : (row*P).logHeight = logHeight ((A*P).row l) := by
    rw [Matrix.logHeight_def]
    exact Height.logHeight_comp_equiv (Equiv.punitProd β) ((A*P).row l)
  rw [ha,hb] at H
  exact (arakelovLogHeight_le_mul_log_natCard_add_logHeight _).trans
    (add_le_add_right (H.trans (by linarith only [logHeight_le_logHeightAff (A.row l)])) _)

omit [NumberField k] in
/-- Composing an exact monomial test matrix with a polynomial coefficient
matrix gives the exact compatibility equations for the specified sections. -/
theorem mulVec_composedSectionTest_iff {V : Type*} [AddCommGroup V] [Module k V]
    (v : α → V) (A : Matrix γ α k) (hA : ∀ c : α → k, A *ᵥ c = 0 ↔ (∑ t, c t • v t) = 0)
    (P : Matrix α β k) (c : β → k) :
    (A*P) *ᵥ c = 0 ↔ (∑ j, c j • ∑ t, P t j • v t) = 0 := by
  rw [← Matrix.mulVec_mulVec,hA]
  have h : (∑ t, (P *ᵥ c) t • v t) = ∑ j, c j • ∑ t, P t j • v t := by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [h]

end GonalityDensity

#print axioms GonalityDensity.arakelovLogHeight_composedRow_le
#print axioms GonalityDensity.mulVec_composedSectionTest_iff
