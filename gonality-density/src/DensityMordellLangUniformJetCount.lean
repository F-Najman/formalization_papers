import DensityMordellLangFormalJetCount
import DensityMordellLangFormalBlockRadius
import Mathlib.Data.Nat.Choose.Bounds

/-! # Uniform exponential term counts for the reciprocal-weight jet estimate -/

namespace GonalityDensity

open MvPolynomial Finset Finsupp
open scoped ENNReal

variable {F η σ : Type*} [Field F] [Fintype η] [Fintype σ]

/-- At fixed ambient dimension, the number of terms in the formal
expansion contributes only a linear degree cost to logarithmic height. -/
theorem formalPolynomialJetCount_le_two_pow (P : MvPolynomial η F) (e : σ →₀ ℕ) :
    formalPolynomialJetCount P e ≤ 2^((Fintype.card η+Fintype.card σ)*P.totalDegree+e.degree) := by
  classical
  let D := P.totalDegree
  let box (a : P.support) (i : η) : Fin (D+1) :=
    ⟨a.val i,Nat.lt_succ_of_le ((monomial_le_degreeOf i a.property).trans (degreeOf_le_totalDegree P i))⟩
  have hbox : Function.Injective box := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  have hc : P.support.card ≤ (2^D)^Fintype.card η := by
    have H := Fintype.card_le_of_injective box hbox
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at H
    exact H.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := D)) _)
  have hdeg (m : η →₀ ℕ) (hm : m ∈ P.support) : m.degree ≤ D := by
    exact Finset.le_sup (f := Finsupp.degree) hm
  have hmono (m : η →₀ ℕ) (hm : m ∈ P.support) :
      formalMonomialJetCount m e ≤ 2^(Fintype.card σ*D+e.degree) := by
    apply (formalMonomialJetCount_le m e).trans
    calc (∏ i : σ, m.degree.multichoose (e i)) ≤ ∏ i : σ, 2^(D+e i) := by
           apply Finset.prod_le_prod
           intro i _
           rw [Nat.multichoose_eq]
           exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
             (by have := hdeg m hm; omega))
         _ = _ := by
           rw [prod_pow_eq_pow_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
           congr 2
           rw [Finsupp.degree_apply,← Finsupp.sum_fintype e (fun _ x ↦ x) (fun _ ↦ rfl)]
           rfl
  change (∑ m ∈ P.support, formalMonomialJetCount m e) ≤ _
  apply (sum_le_sum hmono).trans
  rw [sum_const,nsmul_eq_mul]
  apply (Nat.mul_le_mul_right _ hc).trans_eq
  rw [← pow_mul,← pow_add]
  congr 1
  dsimp [D]
  ring

/-- For index below t≤1, each differentiation block uses at most its
entire degree budget. -/
theorem degree_le_sum_of_low_reciprocal_index {κ : Type*} [Fintype κ] {τ : κ → Type*}
    [∀ i, Fintype (τ i)] (r : κ → ℕ) (hr : ∀ i, 0 < r i) (t : ℝ) (ht : t ≤ 1)
    (e : (Σ i, τ i) →₀ ℕ) (he : e.weight (fun i ↦ (r i.1 : ENNReal)⁻¹) < ENNReal.ofReal t) :
    e.degree ≤ ∑ i, r i := by
  classical
  have hsum : ∑ i, formalBlockJetDegree i e = e.degree := by
    simp only [formalBlockJetDegree,Finsupp.weight_apply,Finsupp.sum,Finsupp.degree_apply]
    rw [Finset.sum_comm]
    simp
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  apply (formalBlockJetDegree_le_pred_ceil_of_reciprocal r hr t e he i).trans
  have hceil : ⌈t*(r i:ℝ)⌉₊ ≤ r i := Nat.ceil_le.mpr (by nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (r i) : 0 ≤ (r i:ℝ))])
  omega

end GonalityDensity

#print axioms GonalityDensity.formalPolynomialJetCount_le_two_pow
#print axioms GonalityDensity.degree_le_sum_of_low_reciprocal_index
