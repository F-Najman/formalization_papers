import X1191.PrimeEulerTaylor
import X1191.PrimeSiegelOrders
import X1191.SiegelNormalization

/-! The leading monomial and normalized Euler product at the width-p cusp. -/
open Complex TauCeti TauCeti.ModularForm TauCeti.RiemannSurface
open _root_.UpperHalfPlane hiding I
open Subgroup.CompactifiedQuotient
open scoped Real MatrixGroups
namespace X1191.PrimeEulerIdentity
open PrimeProduct PrimeSiegelOrders PrimeEulerTaylor
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private theorem level_eq (hp : 5 ≤ p) : 2*((p-1)/2)+1 = p := by
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  omega

private theorem exp_pow (z : ℂ) (k : ℕ) :
    cexp (2 * π * I * (((k : ℝ) / p : ℝ) * z)) = Function.Periodic.qParam p z ^ k := by
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem exp_level (z : ℂ) :
    cexp (2 * π * I * z) = Function.Periodic.qParam p z ^ p := by
  simpa [NeZero.ne (p : ℂ)] using exp_pow (p := p) z p

private theorem expandFactor (hp : 5 ≤ p) {x : ℂ} (hx : x ≠ 0) (hr : ‖x‖ < 1) (k : ℕ) (hk : k ≤ p) :
    (1 - x^k) *
      ((∏' n : ℕ, (1 - (x^p)^(n+1) * x^k)) *
       ∏' n : ℕ, (1 - (x^p)^(n+1) * (x^k)⁻¹)) = factorAt ((p-1)/2) k x := by
  have hh : (1 - x^k) * (∏' n : ℕ, (1 - (x^p)^(n+1) * x^k)) = half ((p-1)/2) k x := by
    unfold half
    rw [level_eq hp]
    conv_rhs => simp only [pow_add, pow_mul]
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - (x^p)^n * x^k)
      (multipliable_one_sub_pow_mul (norm_pow_lt_one hr (NeZero.ne p : p ≠ 0)) _)]
    simp only [pow_zero, one_mul]
  rw [← mul_assoc, hh]
  unfold factorAt
  rw [level_eq hp]
  apply congrArg (half ((p-1)/2) k x * ·)
  unfold half
  rw [level_eq hp]
  apply tprod_congr
  intro n
  apply congrArg (fun a : ℂ ↦ 1-a)
  rw [← pow_mul, show p * (n+1) = p*n+(p-k)+k by rw [Nat.mul_succ]; omega, pow_add, mul_inv_cancel_right₀ (pow_ne_zero k hx)]

/-- A single unscaled Siegel function is its leading phase times the two residue-class products. -/
theorem single (hp : 5 ≤ p) (k : Idx p) (τ : ℍ) : siegelFunction (parameter p k) τ =
    -cexp (π * I * bernoulliFun 2 (((k.val+1 : ℕ) : ℝ)/p) * (τ : ℂ)) *
      factorAt ((p-1)/2) (k.val+1) (Function.Periodic.qParam p τ) := by
  rw [siegelFunction_eq_mul_tprod_mul_tprod _ τ.im_pos]
  simp only [parameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ofReal_zero, zero_mul, mul_zero, exp_zero, mul_one, add_zero, ofReal_div, ofReal_natCast,
     Complex.exp_neg]
  have hw := exp_pow (p := p) (τ : ℂ) (k.val+1)
  simp only [ofReal_div, ofReal_natCast] at hw
  rw [hw, exp_level (p := p) (τ : ℂ), mul_assoc, expandFactor hp (Function.Periodic.qParam_ne_zero (h := (p : ℝ)) (τ : ℂ))
    (Function.Periodic.norm_qParam_lt_one (by positivity) τ.im_pos) _ (by have := k.isLt; omega)]

abbrev cuspExponent (G : MeromorphicFunction (Surface p)) : ℤ :=
  cuspOrder G ((PrimeCusps.group p).cuspOrbitOfSL2Z 1)

private theorem leading_sum (hp : 5 ≤ p) (e : Idx p → ℤ) (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    ∑ i, (e i : ℂ) * (bernoulliFun 2 (((i.val+1 : ℕ) : ℝ)/p) : ℂ) =
      2*(cuspExponent G : ℂ)/p := by
  obtain ⟨n,hn,hr⟩ := order_at_cusp hp e G hG 1
  have hw : width p 1 = p := by simp [width]
  have hfract (i : Idx p) : Int.fract (((i.val+1 : ℕ) : ℝ)/p) = ((i.val+1 : ℕ) : ℝ)/p := by
    apply Int.fract_eq_self.mpr
    refine ⟨by positivity, (div_lt_one (by positivity : 0 < (p : ℝ))).mpr ?_⟩
    exact_mod_cast (show i.val+1 < p by have := i.isLt; omega)
  simp only [hw, show ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 0) = 1 by rfl, Int.cast_one, mul_one,
    hfract, ← mul_div_assoc, ← Finset.sum_div] at hr
  rw [cuspExponent, cuspOrder_eq_of_order_eq hn]
  have he : (∑ i, (e i : ℝ) * bernoulliFun 2 (((i.val+1 : ℕ) : ℝ)/p)) = 2*(n : ℝ)/p := by
    apply (eq_div_iff (by positivity : (p : ℝ) ≠ 0)).mpr
    linear_combination -2*hr
  exact_mod_cast he

/-- The actual analytic Siegel product has integral cusp exponent, unit leading
coefficient and the Euler factors in the classes ±1 through ±(p−1)/2. -/
theorem product_eq (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ))
    (τ : ℍ) : product p e τ = Function.Periodic.qParam p τ ^ cuspExponent G *
      reduced ((p-1)/2) e (Function.Periodic.qParam p τ) := by
  unfold product
  simp_rw [single hp, show ∀ c : ℂ, -cexp c = (-1) * cexp c by simp, mul_zpow, Finset.prod_mul_distrib]
  have hsgn : (∏ i, (-1 : ℂ)^e i) = 1 := by
    have hsum (S : Finset (Idx p)) : ∏ i ∈ S, (-1 : ℂ)^e i = (-1)^(∑ i ∈ S, e i) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ (by norm_num)]
    rw [hsum, ha.1, zpow_mul, show (-1 : ℂ)^(12 : ℤ) = 1 by norm_num, one_zpow]
  rw [hsgn, one_mul]
  apply congrArg₂ (· * ·)
  · simp_rw [← Complex.exp_intCast_mul]
    rw [← Complex.exp_sum, Function.Periodic.qParam, ← Complex.exp_intCast_mul]
    apply congrArg cexp
    calc
      _ = (π * I * (τ : ℂ)) * ∑ i, (e i : ℂ) * (bernoulliFun 2 (((i.val+1 : ℕ) : ℝ)/p) : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ by ring)
      _ = _ := by rw [leading_sum hp e G hG]; push_cast; ring
  · rfl

#print axioms product_eq
end
end X1191.PrimeEulerIdentity
