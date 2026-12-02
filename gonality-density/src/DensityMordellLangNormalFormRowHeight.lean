import DensityMordellLangEtaleJetArithmetic
import DensityMordellLangDeterminantHeight
import TauCeti.RingTheory.MvPolynomial.Abv.Coeff
import TauCeti.NumberTheory.Height.Arakelov.Comparison

/-! # Linear height cost of coefficient rows from fixed polynomial multiplication matrices -/

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues TauCeti

variable {k σ ι n : Type*} [Field k] [NumberField k] [Fintype n] [DecidableEq n]

private theorem matrix_identity_coeff_bound (v : AbsoluteValue k ℝ) (i j : n) (a : σ →₀ ℕ) :
    v (((1 : Matrix n n (MvPolynomial σ k)) i j).coeff a) ≤ 1 := by
  classical
  by_cases hij : i = j <;> by_cases ha : a = 0 <;> simp [Matrix.one_apply,hij,ha, MvPolynomial.coeff_one, eq_comm]

/-- At the infinite places the number of summands depends on the fixed
matrices at each multiplication. It does not depend on the support of the
accumulated product. -/
theorem arch_matrix_word_coeff_bound (v : AbsoluteValue k ℝ)
    (M : ι → Matrix n n (MvPolynomial σ k)) (S : ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hS : ∀ l i j, (M l i j).support.card ≤ S)
    (hcoeff : ∀ l i j a, v ((M l i j).coeff a) ≤ X) (w : List ι) (i j : n) (a : σ →₀ ℕ) :
    v ((((w.map M).prod) i j).coeff a) ≤ ((Fintype.card n : ℝ)*S*X)^w.length := by
  induction w generalizing i j a with
  | nil => simpa using matrix_identity_coeff_bound v i j a
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_apply, MvPolynomial.coeff_sum]
    apply (v.sum_le _ _).trans
    let B : ℝ := Fintype.card n * (S : ℝ) * X
    have hB : 0 ≤ B := by dsimp [B]; positivity
    calc _ ≤ ∑ _t : n, (S : ℝ)*(X*B^w.length) := by
           apply sum_le_sum
           intro t _
           apply (MvPolynomial.abv_coeff_mul_le _ _ (hcoeff l i t) (ih t j) a).trans
           gcongr; exact_mod_cast hS l i t
         _ = _ := by simp [B, pow_succ]; ring

/-- At a nonarchimedean place taking coefficients of a matrix product
introduces no combinatorial height cost. -/
theorem nonarch_matrix_word_coeff_bound (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (M : ι → Matrix n n (MvPolynomial σ k)) (X : ℝ) (hX : 1 ≤ X)
    (hcoeff : ∀ l i j a, v ((M l i j).coeff a) ≤ X) (w : List ι) (i j : n) (a : σ →₀ ℕ) :
    v ((((w.map M).prod) i j).coeff a) ≤ X^w.length := by
  induction w generalizing i j a with
  | nil => simpa using matrix_identity_coeff_bound v i j a
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_apply, MvPolynomial.coeff_sum]
    apply abv_nonarchimedean_sum_le_const v hv _ _ (by positivity)
    intro t _
    rw [pow_succ']
    exact MvPolynomial.abv_coeff_mul_le_of_isNonarchimedean _ _ hv (hcoeff l i t) (ih t j) a

/-- For coefficient rows of words of length at most D in fixed polynomial
matrices, the affine coefficient height of the entire row grows linearly in D.
The estimate is independent of the number of selected entries. -/
theorem logHeightAff_matrix_word_coefficients_le [Fintype ι]
    (M : ι → Matrix n n (MvPolynomial σ k))
    {I : Type*} [Finite I] (x : I → k)
    (hx : ∀ l i j a, (M l i j).coeff a = 0 ∨ ∃ u, (M l i j).coeff a = x u)
    (S : ℕ) (hS : ∀ l i j, (M l i j).support.card ≤ S)
    {J : Type*} [Finite J] (w : J → List ι) (i j : J → n) (a : J → (σ →₀ ℕ))
    (D : ℕ) (hD : ∀ l, (w l).length ≤ D) :
    Height.logHeightAff (fun l ↦ (((w l).map M).prod (i l) (j l)).coeff (a l)) ≤
      D * (totalWeight k * Real.log (max 1 (Fintype.card n * S : ℕ)) + Height.logHeightAff x) := by
  classical
  let C : ℝ := max 1 (Fintype.card n * S : ℕ)
  have hC : 1 ≤ C := by dsimp [C]; exact_mod_cast (le_max_left 1 (Fintype.card n * S))
  let X (v : AbsoluteValue k ℝ) := max (⨆ u, v (x u)) 1
  have hX (v) : 1 ≤ X v := le_max_right _ _
  have hx' (v : AbsoluteValue k ℝ) (l i j a) : v ((M l i j).coeff a) ≤ X v :=
    (coefficient_le_tupleSup v x (hx l i j a)).trans (le_max_left _ _)
  apply (logHeightAff_le_of_local_affineFactor_pow x _ (C^D) (one_le_pow₀ hC) D ?_ ?_).trans_eq
  · rw [Real.log_pow]; dsimp [C]; ring
  · intro v _ l
    apply (arch_matrix_word_coeff_bound v M S (X v) (hX v) hS (hx' v) _ _ _ _).trans
    have hc : (Fintype.card n : ℝ)*S ≤ C := by dsimp [C]; exact_mod_cast le_max_right 1 (Fintype.card n*S)
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (hX v))) _).trans ?_
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC (hX v)) (hD l)
  · intro v l
    apply (nonarch_matrix_word_coeff_bound v.val (isNonarchimedean _ v.property) M
      (X v.val) (hX _) (hx' _) _ _ _ _).trans
    exact pow_le_pow_right₀ (hX _) (hD l)

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_matrix_word_coefficients_le
