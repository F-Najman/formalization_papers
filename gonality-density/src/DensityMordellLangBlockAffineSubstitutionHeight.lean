import DensityMordellLangBlockAffineSubstitutionDegree
import DensityMordellLangAffineHeightLocalProduct

/-! # Joint coefficient heights after affine substitution within each block -/

open Finset MvPolynomial Height AdmissibleAbsValues

namespace GonalityDensity

universe u v

variable {k α β J : Type u} {κ : Type v} [Field k] [NumberField k] [Fintype α] [Fintype β]
  [Fintype κ] [DecidableEq κ] [Finite J] {I : κ → Type u} [∀ i, Finite (I i)]

set_option backward.isDefEq.respectTransparency false in
/-- Substitution by blockwise affine forms costs linearly in the degree of
each block. The joint affine height of the original numerator coefficients
enters with coefficient one, even when the degrees grow. -/
theorem logHeightAff_blockAffineSubstitution_joint_coefficients_le
    (b : α → κ) (c : β → κ)
    (L : α → MvPolynomial β k) (Q : J → MvPolynomial α k) (R : κ → ℕ)
    (x : ∀ i, I i → k)
    (hL : ∀ a i, (L a).weightedTotalDegree (fun t => if c t = i then 1 else 0) ≤
      if b a = i then 1 else 0)
    (hx : ∀ a m, (L a).coeff m = 0 ∨ ∃ j, (L a).coeff m = x (b a) j)
    (hQ : ∀ j, ∀ m ∈ (Q j).support, ∀ i, monomialBlockDegree b m i ≤ R i) :
    let U : J → MvPolynomial β k := fun j => aeval L (Q j)
    let w (e : Σ j : J, (U j).support) := (U e.1).coeff e.2
    let q (e : Σ j : J, (Q j).support) := (Q e.1).coeff e.2
    logHeightAff w ≤ logHeightAff q +
      ∑ i, R i * (logHeightAff (x i) +
        totalWeight k * (Fintype.card α + Fintype.card β + 1) * Real.log 2) := by
  classical
  intro U w q
  let V : Option κ → Type u
    | none => Σ j : J, (Q j).support
    | some i => I i
  letI : ∀ i, Finite (V i) := by intro i; cases i <;> dsimp only [V] <;> infer_instance
  let E : Option κ → ℕ := fun o => o.elim 1 R
  let X : ∀ i, V i → k
    | none, v => q v
    | some i, v => x i v
  let N := (Fintype.card α + Fintype.card β + 1) * ∑ i, R i
  let z (a : α) : MvPowerSeries β k := L a
  let M (v : AbsoluteValue k ℝ) (i : κ) := max (⨆ j, v (x i j)) 1
  let H (v : AbsoluteValue k ℝ) := max (⨆ j, v (q j)) 1
  have hM v i : 1 ≤ M v i := le_max_right _ _
  have hH v : 0 ≤ H v := zero_le_one.trans (le_max_right _ _)
  have he (v : AbsoluteValue k ℝ) (a : α) (m : β →₀ ℕ) :
      v (MvPowerSeries.coeff m (z a)) ≤ M v (b a) := by
    change v (MvPowerSeries.coeff m ((L a : MvPolynomial β k) : MvPowerSeries β k)) ≤ _
    rw [MvPolynomial.coeff_coe]
    rcases hx a m with h | ⟨j,h⟩
    · rw [h,map_zero]
      exact zero_le_one.trans (hM v (b a))
    · rw [h]
      exact (le_ciSup (Finite.bddAbove_range fun t => v (x (b a) t)) j).trans (le_max_left ..)
  have hcoef v j m (hm : m ∈ (Q j).support) : v ((Q j).coeff m) ≤ H v :=
    (le_ciSup (Finite.bddAbove_range fun t => v (q t)) ⟨j,⟨m,hm⟩⟩).trans (le_max_left ..)
  have hEval (e : Σ j : J, (U j).support) :
      MvPowerSeries.coeff e.2.val (aeval z (Q e.1)) = w e := by
    have hh := MvPolynomial.comp_aeval_apply (φ := MvPolynomial.coeToMvPowerSeries.algHom k)
      L (Q e.1)
    change ((U e.1 : MvPolynomial β k) : MvPowerSeries β k) = aeval z (Q e.1) at hh
    rw [← hh, MvPolynomial.coeff_coe]
  have hcount (e : Σ j : J, (U j).support) : formalPolynomialJetCount (Q e.1) e.2.val ≤ 2^N := by
    have hd := totalDegree_le_sum_monomialBlockDegree b (Q e.1) R (hQ e.1)
    have hU := totalDegree_le_sum_monomialBlockDegree c (U e.1) R
      (monomialBlockDegree_aeval_le_of_blockAffine b c L (Q e.1) R hL (hQ e.1))
    have hm : e.2.val.degree ≤ (U e.1).totalDegree := Finset.le_sup e.2.property
    apply (formalPolynomialJetCount_le_two_pow _ _).trans
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hd) (hm.trans hU)).trans_eq (by
      simp only [N, Nat.add_mul, one_mul])
  have hFactors (v : AbsoluteValue k ℝ) :
      (∏ i, max (⨆ j, v (X i j)) 1 ^ E i) = H v * ∏ i, M v i ^ R i := by
    rw [Fintype.prod_option]
    change H v ^ 1 * (∏ i, M v i ^ R i) = _
    rw [pow_one]
  have hAr (v : AbsoluteValue k ℝ) (_hv : v ∈ archAbsVal (K := k))
      (e : Σ j : J, (U j).support) :
      v (w e) ≤ (2:ℝ)^N * ∏ i, max (⨆ j, v (X i j)) 1 ^ E i := by
    rw [← hEval e,hFactors]
    have h := abv_coeff_formal_polynomial_section_le v z (Q e.1) b (M v) R (hM v)
      1 (H v) zero_le_one (hH v) (by simpa using he v) (hcoef v e.1) (hQ e.1) e.2.val
    refine (by simpa only [one_pow,mul_one] using h : _ ≤
      (formalPolynomialJetCount (Q e.1) e.2.val : ℝ) * (H v * ∏ i, M v i ^ R i)).trans ?_
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast hcount e
    · positivity
  have hNon (v : nonarchAbsVal (K := k)) (e : Σ j : J, (U j).support) :
      v.val (w e) ≤ ∏ i, max (⨆ j, v.val (X i j)) 1 ^ E i := by
    rw [← hEval e,hFactors]
    have h := abv_coeff_formal_polynomial_section_le_of_isNonarchimedean v.val
      (Height.AdmissibleAbsValues.isNonarchimedean _ v.property) z (Q e.1) b (M v.val) R (hM v.val)
        1 (H v.val) zero_le_one (hH v.val) (by simpa using he v.val) (hcoef v.val e.1) (hQ e.1) e.2.val
    simpa only [one_pow,mul_one] using h
  have hh := logHeightAff_le_of_local_affineFactors_pow X w ((2:ℝ)^N)
    (one_le_pow₀ (by norm_num)) E hAr hNon
  rw [Fintype.sum_option,Real.log_pow] at hh
  simp only [X,E,Option.elim_none,Option.elim_some,Nat.cast_one,one_mul] at hh
  let B : ℝ := totalWeight k * (Fintype.card α + Fintype.card β + 1) * Real.log 2
  have heq : (totalWeight k : ℝ) * ((N : ℝ) * Real.log 2) = ∑ i, (R i : ℝ) * B := by
    rw [← Finset.sum_mul]
    dsimp only [N,B]
    push_cast
    ring
  rw [heq] at hh
  refine hh.trans_eq ?_
  change (∑ i, (R i : ℝ) * B) + (logHeightAff q + ∑ i, (R i : ℝ) * logHeightAff (x i)) =
    logHeightAff q + ∑ i, (R i : ℝ) * (logHeightAff (x i) + B)
  simp only [mul_add,Finset.sum_add_distrib]
  ring

/-- A single coefficient equal to one normalizes the entire original family
at once and makes its affine and projective coefficient heights equal. -/
theorem logHeightAff_eq_logHeight_of_normalized_coefficient
    (x : J → k) (j : J) (hj : x j = 1) :
    logHeightAff x = Height.logHeight x := by
  apply le_antisymm _ (Height.logHeight_le_logHeightAff _)
  have he : (fun i : Option J => i.elim 1 x) = x ∘ (fun i => i.elim j id) := by
    funext i
    cases i <;> simp [hj]
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff_def, ← Height.logHeight_eq_log_mulHeight, he]
  exact Height.logHeight_comp_le _ x

#print axioms logHeightAff_blockAffineSubstitution_joint_coefficients_le
#print axioms logHeightAff_eq_logHeight_of_normalized_coefficient

end GonalityDensity
