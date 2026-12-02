import TauCeti.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.Norm.Basic

/-! # Height bounds for polynomial matrices with fixed structural coefficients -/

open Finset MvPolynomial Height AdmissibleAbsValues
open scoped Nat

namespace GonalityDensity

variable {K σ n : Type*} [Field K] [AdmissibleAbsValues K]
  [Fintype n] [DecidableEq n]

theorem coefficient_le_tupleSup {K U : Type*} [Field K] [Finite U]
    (v : AbsoluteValue K ℝ) (x : U → K) {a : K}
    (ha : a = 0 ∨ ∃ u, a = x u) : v a ≤ ⨆ u, v (x u) := by
  rcases ha with rfl | ⟨u, rfl⟩
  · rw [map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · exact Finite.le_ciSup (fun u ↦ v (x u)) u

/-- A determinant height estimate with a finite joint witness tuple, which can
include the coordinates of several independent input polynomials. -/
theorem logHeight_det_le_of_localCoefficientBounds {ι : Type*} [Finite ι]
    (A : Matrix n n (MvPolynomial σ K)) (x : ι → K) {B : ℕ} (hB : 1 ≤ B)
    (hSupp : ∀ i j, #(A i j).support ≤ B) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), ∀ i j a,
      v ((A i j).coeff a) ≤ C * (⨆ k, v (x k)))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i j a,
      v ((A i j).coeff a) ≤ ⨆ k, v (x k)) :
    A.det.logHeight ≤ Fintype.card n * Height.logHeight x + totalWeight K *
      (Real.log (Fintype.card n)! + Fintype.card n * (Real.log B + Real.log C)) := by
  let d := Fintype.card n
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hD : (1 : ℝ) ≤ d ! * ((B : ℝ) * C) ^ d :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast d.factorial_pos)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB₁ hC))
  have hM (v : AbsoluteValue K ℝ) : 0 ≤ ⨆ k, v (x k) :=
    Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hm : A.det.mulHeight ≤ (d ! * ((B : ℝ) * C) ^ d) ^ totalWeight K * mulHeight x ^ d := by
    rw [MvPolynomial.mulHeight_eq_support]
    refine mulHeight_le_of_forall_iSup_le _ _ hD (p := d) ?_ ?_
    · intro v hv
      refine Real.iSup_le (fun t ↦ ?_) (mul_nonneg (zero_le_one.trans hD) (pow_nonneg (hM v) _))
      refine (Matrix.abv_coeff_det_le A hSupp (harch v hv) t).trans_eq ?_
      simp only [nsmul_eq_mul, d, ← mul_assoc, mul_pow]
    · intro v hv
      exact Real.iSup_le
        (fun t ↦ Matrix.abv_coeff_det_le_of_isNonarchimedean A
          (isNonarchimedean v hv) (hnon v hv) t)
        (pow_nonneg (hM v) _)
  have h := Real.log_le_log (MvPolynomial.mulHeight_pos _) hm
  have hdpos : (0 : ℝ) < d ! := by exact_mod_cast d.factorial_pos
  have hBC : 0 < (B : ℝ) * C :=
    mul_pos (zero_lt_one.trans_le hB₁) (zero_lt_one.trans_le hC)
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hD) _).ne'
    (pow_pos (Height.mulHeight_pos x) _).ne',
    Real.log_pow, Real.log_pow, Real.log_mul hdpos.ne' (pow_pos hBC _).ne',
    Real.log_pow, Real.log_mul (zero_lt_one.trans_le hB₁).ne' (zero_lt_one.trans_le hC).ne'] at h
  rw [MvPolynomial.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
  simpa only [d, add_comm] using h

/-- A mixed coefficient bound for a matrix whose entries sum products of varying
polynomials and fixed polynomials. The coefficient tuples may be padded by zeros. -/
theorem logHeight_det_sum_mul_le {ι U V : Type*} [Fintype ι] [Nonempty ι]
    [Finite U] [Finite V] (P : ι → MvPolynomial σ K)
    (M : n → n → ι → MvPolynomial σ K) (x : U → K) (y : V → K)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hP : ∀ i a, (P i).coeff a = 0 ∨ ∃ u, (P i).coeff a = x u)
    (hM : ∀ i j k a, (M i j k).coeff a = 0 ∨ ∃ v, (M i j k).coeff a = y v)
    {S B : ℕ} (hS : 1 ≤ S) (hB : 1 ≤ B)
    (hSuppM : ∀ i j k, #(M i j k).support ≤ S)
    (hSuppA : ∀ i j, #(∑ k, P k * M i j k : MvPolynomial σ K).support ≤ B) :
    (Matrix.of (fun i j ↦ ∑ k, P k * M i j k)).det.logHeight ≤
      Fintype.card n * (Height.logHeight x + Height.logHeight y) + totalWeight K *
        (Real.log (Fintype.card n)! + Fintype.card n *
          (Real.log B + Real.log ((Fintype.card ι : ℝ) * S))) := by
  let A : Matrix n n (MvPolynomial σ K) := Matrix.of fun i j ↦ ∑ k, P k * M i j k
  let z : U × V → K := fun uv ↦ x uv.1 * y uv.2
  have hι : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hC : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * S :=
    one_le_mul_of_one_le_of_one_le hι (by exact_mod_cast hS)
  have local_eq (v : AbsoluteValue K ℝ) :
      (⨆ q, v (z q)) = (⨆ u, v (x u)) * (⨆ w, v (y w)) :=
    Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v x y
  rw [← Height.logHeight_fun_mul_eq hx hy]
  refine logHeight_det_le_of_localCoefficientBounds A z hB hSuppA hC ?_ ?_
  · intro v _ i j a
    rw [local_eq]
    change v ((∑ k, P k * M i j k : MvPolynomial σ K).coeff a) ≤ _
    rw [MvPolynomial.coeff_sum]
    refine (v.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : ι, (S : ℝ) * ((⨆ w, v (y w)) * (⨆ u, v (x u))) := by
        apply sum_le_sum
        intro k _
        rw [mul_comm (P k)]
        apply (MvPolynomial.abv_coeff_mul_le (M i j k) (P k)
          (fun b ↦ coefficient_le_tupleSup v y (hM i j k b))
          (fun b ↦ coefficient_le_tupleSup v x (hP k b)) a).trans
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSuppM i j k)
          (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  · intro v hv i j a
    rw [local_eq]
    change v ((∑ k, P k * M i j k : MvPolynomial σ K).coeff a) ≤ _
    rw [MvPolynomial.coeff_sum]
    refine ((isNonarchimedean v hv).apply_sum_le_sup univ_nonempty).trans
      (Finset.sup'_le _ _ fun k _ ↦ ?_)
    exact MvPolynomial.abv_coeff_mul_le_of_isNonarchimedean (P k) (M i j k)
      (isNonarchimedean v hv) (fun b ↦ coefficient_le_tupleSup v x (hP k b))
      (fun b ↦ coefficient_le_tupleSup v y (hM i j k b)) a

end GonalityDensity

#print axioms GonalityDensity.logHeight_det_le_of_localCoefficientBounds
#print axioms GonalityDensity.logHeight_det_sum_mul_le
