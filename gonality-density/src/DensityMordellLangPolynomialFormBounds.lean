import DensityMordellLangIntegralNormForm
import DensityMordellLangDeterminantHeight

/-! # Height and partial degrees after substituting a fixed homogeneous form -/

namespace GonalityDensity

open Finset MvPolynomial Height AdmissibleAbsValues

variable {k σ ι : Type*} [Field k] [Fintype ι]

private theorem eval_eq_sum_coeff_mul_prod (Q : MvPolynomial ι (MvPolynomial σ k))
    (P : ι → MvPolynomial σ k) :
    MvPolynomial.eval P Q =
      ∑ μ ∈ Q.support, Q.coeff μ * ∏ j : (Σ i : ι, Fin (μ i)), P j.1 := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [eval_monomial, Fintype.prod_sigma (fun j : (Σ i : ι, Fin (μ i)) ↦ P j.1)]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp

private theorem card_exponentOccurrences {R : Type*} [CommSemiring R]
    {Q : MvPolynomial ι R} {d : ℕ} (hQ : Q.IsHomogeneous d)
    {μ : ι →₀ ℕ} (hμ : μ ∈ Q.support) :
    Fintype.card (Σ i : ι, Fin (μ i)) = d := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [hQ.degree_eq_sum_deg_support hμ, ← Finsupp.sum_fintype (f := μ) (g := fun _ m ↦ m)
    (fun _ ↦ rfl)]
  rfl

/-- The partial degrees after substitution are bounded by the degree of the fixed
homogeneous form times the partial degrees of the inputs, plus a fixed offset. -/
theorem degreeOf_eval_polynomialForm_le (Q : MvPolynomial ι (MvPolynomial σ k))
    (P : ι → MvPolynomial σ k) {d : ℕ} (hQ : Q.IsHomogeneous d) (j : σ) {D E : ℕ}
    (hP : ∀ i, (P i).degreeOf j ≤ D) (hC : ∀ μ ∈ Q.support, (Q.coeff μ).degreeOf j ≤ E) :
    (MvPolynomial.eval P Q).degreeOf j ≤ E + d * D := by
  classical
  rw [eval_eq_sum_coeff_mul_prod]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hC μ hμ) ?_)
  refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  calc
    _ ≤ ∑ _i : (Σ i : ι, Fin (μ i)), D := Finset.sum_le_sum fun i _ ↦ hP i.1
    _ = d * D := by simp [card_exponentOccurrences hQ hμ]

variable [Height.AdmissibleAbsValues k]

private theorem logHeight_le_of_localCoefficientBounds {T : Type*} [Finite T]
    (P : MvPolynomial σ k) (z : T → k) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := k), ∀ a, v (P.coeff a) ≤ C * (⨆ i, v (z i)))
    (hnon : ∀ v ∈ nonarchAbsVal (K := k), ∀ a, v (P.coeff a) ≤ ⨆ i, v (z i)) :
    P.logHeight ≤ Height.logHeight z + totalWeight k * Real.log C := by
  have hnonneg (v : AbsoluteValue k ℝ) : 0 ≤ ⨆ i, v (z i) :=
    Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hm : P.mulHeight ≤ C ^ totalWeight k * Height.mulHeight z := by
    rw [MvPolynomial.mulHeight_eq_support, ← pow_one (Height.mulHeight z)]
    apply mulHeight_le_of_forall_iSup_le _ _ hC (p := 1)
    · intro v hv
      rw [pow_one]
      exact Real.iSup_le (fun a ↦ harch v hv a) (mul_nonneg (zero_le_one.trans hC) (hnonneg v))
    · intro v hv
      rw [pow_one]
      exact Real.iSup_le (fun a ↦ hnon v hv a) (hnonneg v)
  have h := Real.log_le_log (MvPolynomial.mulHeight_pos _) hm
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hC) _).ne' (Height.mulHeight_pos _).ne',
    Real.log_pow, add_comm] at h
  exact h

/-- Substitution in a fixed form has linear growth in the joint projective
coefficient height. The additional archimedean cost is logarithmic in a bound
on the number of monomials of the substituted polynomials. -/
theorem logHeight_eval_polynomialForm_le {U V : Type*} [Finite U] [Finite V]
    (Q : MvPolynomial ι (MvPolynomial σ k)) (P : ι → MvPolynomial σ k) {d : ℕ}
    (hQ : Q.IsHomogeneous d) (x : U → k) (y : V → k) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxC : ∀ i a, (P i).coeff a = 0 ∨ ∃ u, (P i).coeff a = x u)
    (hyC : ∀ μ a, (Q.coeff μ).coeff a = 0 ∨ ∃ v, (Q.coeff μ).coeff a = y v)
    {B S A : ℕ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hA : 1 ≤ A) (hcardQ : #Q.support ≤ A)
    (hcardP : ∀ i, #(P i).support ≤ B) (hcardC : ∀ μ ∈ Q.support, #(Q.coeff μ).support ≤ S) :
    (MvPolynomial.eval P Q).logHeight ≤ d * Height.logHeight x + Height.logHeight y +
      totalWeight k * Real.log ((A : ℝ) * S * B ^ d) := by
  classical
  let T := Fin d → U
  let f : T → k := fun s ↦ ∏ j, x (s j)
  let z : V × T → k := fun s ↦ y s.1 * f s.2
  have hf : f ≠ 0 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    have hu' : x u ≠ 0 := hu
    exact Function.ne_iff.mpr ⟨fun _ ↦ u, by simp [f, hu']⟩
  have hz : Height.logHeight z = d * Height.logHeight x + Height.logHeight y := by
    rw [show Height.logHeight z = Height.logHeight y + Height.logHeight f from
      Height.logHeight_fun_mul_eq hy hf]
    rw [show Height.logHeight f = ∑ _j : Fin d, Height.logHeight x from
      Height.logHeight_fun_prod_eq (x := fun _ : Fin d ↦ x) (fun _ ↦ hx)]
    simp [nsmul_eq_mul, add_comm]
  have loc_z (v : AbsoluteValue k ℝ) :
      (⨆ q, v (z q)) = (⨆ i, v (y i)) * (⨆ i, v (x i)) ^ d := by
    rw [show (⨆ q, v (z q)) = (⨆ i, v (y i)) * ⨆ i, v (f i) from
      Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v y f]
    congr 1
    simp only [f, map_prod]
    rw [Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass v (x := fun _ : Fin d ↦ x)]
    simp
  have hC : (1 : ℝ) ≤ (A : ℝ) * S * B ^ d :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA) (by exact_mod_cast hS))
      (one_le_pow₀ (by exact_mod_cast hB))
  rw [← hz]
  refine logHeight_le_of_localCoefficientBounds _ z hC ?_ ?_
  · intro v _ a
    let X := ⨆ i, v (x i)
    let Y := ⨆ i, v (y i)
    have hX : 0 ≤ X := Real.iSup_nonneg fun _ ↦ v.nonneg _
    have hY : 0 ≤ Y := Real.iSup_nonneg fun _ ↦ v.nonneg _
    rw [loc_z, eval_eq_sum_coeff_mul_prod, MvPolynomial.coeff_sum]
    change v (∑ μ ∈ Q.support, (Q.coeff μ * ∏ j : (Σ i : ι, Fin (μ i)), P j.1).coeff a) ≤
      ((A : ℝ) * S * B ^ d) * (Y * X ^ d)
    refine (v.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _μ ∈ Q.support, (S : ℝ) * (Y * ((B : ℝ) * X) ^ d) := by
        apply Finset.sum_le_sum
        intro μ hμ
        have hprod (t : σ →₀ ℕ) :
            v ((∏ j : (Σ i : ι, Fin (μ i)), P j.1).coeff t) ≤ ((B : ℝ) * X) ^ d := by
          refine (MvPolynomial.abv_coeff_prod_le (v := v) (s := univ)
            (fun j : (Σ i : ι, Fin (μ i)) ↦ P j.1) (C := fun _ ↦ X)
            (fun j _ b ↦ coefficient_le_tupleSup v x (hxC j.1 b)) t).trans ?_
          calc
            _ ≤ ∏ _j : (Σ i : ι, Fin (μ i)), (B : ℝ) * X := by
              apply Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by positivity) hX)
              intro j _
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardP j.1) hX
            _ = _ := by rw [prod_const, card_univ, card_exponentOccurrences hQ hμ]
        refine (MvPolynomial.abv_coeff_mul_le (Q.coeff μ) _
          (fun b ↦ coefficient_le_tupleSup v y (hyC μ b)) hprod a).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardC μ hμ)
          (mul_nonneg hY (pow_nonneg (mul_nonneg (by positivity) hX) _))
      _ ≤ (A : ℝ) * S * B ^ d * (Y * X ^ d) := by
        rw [sum_const, nsmul_eq_mul, mul_pow]
        calc
          _ ≤ (A : ℝ) * ((S : ℝ) * (Y * ((B : ℝ) ^ d * X ^ d))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcardQ) (by positivity)
          _ = _ := by ring
  · intro v hv a
    let X := ⨆ i, v (x i)
    let Y := ⨆ i, v (y i)
    have hXY : 0 ≤ Y * X ^ d :=
      mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg
        (Real.iSup_nonneg fun _ ↦ v.nonneg _) _)
    rw [loc_z, eval_eq_sum_coeff_mul_prod, MvPolynomial.coeff_sum]
    by_cases hne : Q.support.Nonempty
    · refine ((isNonarchimedean v hv).apply_sum_le_sup hne).trans
        (Finset.sup'_le _ _ fun μ hμ ↦ ?_)
      apply MvPolynomial.abv_coeff_mul_le_of_isNonarchimedean _ _ (isNonarchimedean v hv)
        (fun b ↦ coefficient_le_tupleSup v y (hyC μ b)) _ a
      intro t
      refine (MvPolynomial.abv_coeff_prod_le_of_isNonarchimedean (v := v) (s := univ)
        (fun j : (Σ i : ι, Fin (μ i)) ↦ P j.1) (isNonarchimedean v hv) (C := fun _ ↦ X)
        (fun j _ b ↦ coefficient_le_tupleSup v x (hxC j.1 b)) t).trans_eq ?_
      rw [prod_const, card_univ, card_exponentOccurrences hQ hμ]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]
      exact hXY

end GonalityDensity

#print axioms GonalityDensity.degreeOf_eval_polynomialForm_le
#print axioms GonalityDensity.logHeight_eval_polynomialForm_le
