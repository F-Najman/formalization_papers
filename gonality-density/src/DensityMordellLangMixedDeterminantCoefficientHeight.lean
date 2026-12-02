import DensityMordellLangAffineHeightLocalProduct
import TauCeti.RingTheory.MvPolynomial.Abv.Coeff

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues
open scoped Nat

/-- A determinant multiplies each independent input-height cost by the
matrix size. The same estimate holds for every tuple of its coefficients. -/
theorem logHeightAff_det_coefficients_le_of_mixed_local_bound
    {k τ I κ U : Type*} [Field k] [NumberField k] [Fintype I] [DecidableEq I]
    [Fintype κ] [Finite U] {J : κ → Type*} [∀ i, Finite (J i)]
    (A : Matrix I I (MvPolynomial τ k)) (x : ∀ i, J i → k)
    (e : κ → ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (S : ℕ) (hS : 1 ≤ S)
    (hSupp : ∀ i j, (A i j).support.card ≤ S)
    (hA : ∀ v ∈ archAbsVal (K := k), ∀ i j a,
      v ((A i j).coeff a) ≤ Q * ∏ l, max (⨆ u, v (x l u)) 1 ^ e l)
    (hN : ∀ v : nonarchAbsVal (K := k), ∀ i j a,
      v.val ((A i j).coeff a) ≤ ∏ l, max (⨆ u, v.val (x l u)) 1 ^ e l)
    (a : U → τ →₀ ℕ) :
    Height.logHeightAff (fun u ↦ A.det.coeff (a u)) ≤
      totalWeight k * (Real.log (Fintype.card I)! +
        Fintype.card I * (Real.log S + Real.log Q)) +
        Fintype.card I * ∑ l, e l * Height.logHeightAff (x l) := by
  let d := Fintype.card I
  let C : ℝ := d ! * ((S:ℝ) * Q)^d
  have hS' : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos d)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS' hQ))
  have H := logHeightAff_le_of_local_affineFactors_pow x
    (fun u ↦ A.det.coeff (a u)) C hC (fun i ↦ e i * d) (fun v hv u ↦ ?_) (fun v u ↦ ?_)
  · refine H.trans_eq ?_
    dsimp [C]
    rw [Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero d) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  · have hh := Matrix.abv_coeff_det_le A hSupp (hA v hv) (a u)
    refine hh.trans_eq ?_
    simp only [nsmul_eq_mul,C,d,mul_pow,pow_mul,Finset.prod_pow]
    ring
  · have hh := Matrix.abv_coeff_det_le_of_isNonarchimedean A
      (isNonarchimedean v.val v.property) (hN v) (a u)
    refine hh.trans_eq ?_
    simp [Finset.prod_pow,pow_mul,d]

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_det_coefficients_le_of_mixed_local_bound
