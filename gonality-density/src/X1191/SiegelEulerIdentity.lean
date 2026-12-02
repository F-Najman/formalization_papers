import X1191.SiegelEulerFactors
import X1191.SiegelNormalization

/-! The Siegel product on the period plane in the local variable q = exp(2πiτ/191). -/
open Complex TauCeti TauCeti.ModularForm
open _root_.UpperHalfPlane hiding I
open scoped Real
namespace X1191.SiegelEulerIdentity
open CuspOrders SiegelOrders SiegelEulerTaylor
noncomputable section
set_option maxRecDepth 4000

private theorem label_range : ∀ i : Idx, 0 < label i ∧ label i ≤ 95 := by decide +kernel

private def ordinal (i : Idx) : Fin 95 := ⟨label i - 1, by have := label_range i; omega⟩

def labelEquiv : Idx ≃ Fin 95 := Equiv.ofBijective ordinal <| Finite.surjective_iff_bijective.mp (by
  intro j
  obtain ⟨i,hi⟩ := labels_cover j
  exact ⟨i, Fin.ext (by simp [ordinal, hi])⟩)

theorem labelEquiv_spec (i : Idx) : (labelEquiv i).val + 1 = label i := by
  change label i - 1 + 1 = _
  have := label_range i
  omega

private theorem exp_pow (z : ℂ) (k : ℕ) :
    cexp (2 * π * I * (((k : ℝ) / 191 : ℝ) * z)) =
      Function.Periodic.qParam 191 z ^ k := by
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem exp_level (z : ℂ) :
    cexp (2 * π * I * z) = Function.Periodic.qParam 191 z ^ 191 := by
  simpa using exp_pow z 191

private theorem expandFactor {x : ℂ} (hx : x ≠ 0) (hr : ‖x‖ < 1) (k : ℕ) (hk : k ≤ 191) :
    (1 - x^k) *
      ((∏' n : ℕ, (1 - (x^191)^(n+1) * x^k)) *
       ∏' n : ℕ, (1 - (x^191)^(n+1) * (x^k)⁻¹)) = factorAt k x := by
  have hh : (1 - x^k) * (∏' n : ℕ, (1 - (x^191)^(n+1) * x^k)) = half k x := by
    unfold half
    conv_rhs => simp only [pow_add, pow_mul]
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - (x^191)^n * x^k)
      (multipliable_one_sub_pow_mul (norm_pow_lt_one hr (by decide : 191 ≠ 0)) _)]
    simp only [pow_zero, one_mul]
  rw [← mul_assoc, hh]
  unfold factorAt
  apply congrArg (half k x * ·)
  unfold half
  apply tprod_congr
  intro n
  apply congrArg (fun a : ℂ ↦ 1-a)
  rw [← pow_mul, show 191 * (n+1) = 191*n+(191-k)+k by omega, pow_add, mul_inv_cancel_right₀ (pow_ne_zero k hx)]

/-- A single unscaled Siegel function is its leading phase times the two residue-class products. -/
theorem single (k : Idx) (τ : ℍ) : siegelFunction (parameter k) τ =
    -cexp (π * I * bernoulliFun 2 ((label k : ℝ)/191) * (τ : ℂ)) *
      factorAt (label k) (Function.Periodic.qParam 191 τ) := by
  rw [siegelFunction_eq_mul_tprod_mul_tprod _ τ.im_pos]
  simp only [parameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ofReal_zero, zero_mul, mul_zero, exp_zero, mul_one, add_zero, ofReal_div, ofReal_natCast,
    ofReal_ofNat, Complex.exp_neg]
  have hw := exp_pow (τ : ℂ) (label k)
  push_cast at hw
  rw [hw, exp_level (τ : ℂ), mul_assoc, expandFactor (Function.Periodic.qParam_ne_zero (h := (191 : ℝ)) (τ : ℂ))
    (Function.Periodic.norm_qParam_lt_one (by norm_num) τ.im_pos) _ (by have := label_range k; omega)]

private theorem kernel_coord : ∀ k : Idx,
    kernel k = 6 * (label k : ℤ) * (label k - 191) + 191^2 := by decide +kernel

private theorem leading_sum (e : CuspOrders.Vector) (s : ℤ) (ha : Admissible e s) :
    (∑ i, (e i : ℂ) * (bernoulliFun 2 ((label i : ℝ)/191) : ℂ)) = 2*(orderAt e 0 : ℂ)/191 := by
  have H := scaledOrder_eq e s ha 0
  simp only [scaledOrder, zero_add] at H
  have HC : ∑ i, (kernel i : ℂ) * (e i : ℂ) = 2292 * (orderAt e 0 : ℂ) := by exact_mod_cast H
  have h (i : Idx) : (kernel i : ℂ) =
      (2292*191/2 : ℂ) * (bernoulliFun 2 ((label i : ℝ)/191) : ℂ) := by
    rw [kernel_coord, bernoulliFun_two]
    push_cast
    ring
  have hh : (2292*191/2 : ℂ) * (∑ i, (e i : ℂ) * (bernoulliFun 2 ((label i : ℝ)/191) : ℂ)) =
      2292 * (orderAt e 0 : ℂ) := by
    rw [← HC, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [h]; ring)
  linear_combination (2 / (2292*191) : ℂ) * hh

/-- The complete product has leading coefficient one, its integral width-191 cusp exponent,
and exactly the normalized Euler product of factors indexed by the residues ±k. -/
theorem product_eq (e : CuspOrders.Vector) (s : ℤ) (ha : Admissible e s) (τ : ℍ) :
    product e τ = Function.Periodic.qParam 191 τ ^ orderAt e 0 *
       reduced (e ∘ labelEquiv.symm) (Function.Periodic.qParam 191 τ) := by
  unfold product
  simp_rw [single, show ∀ c : ℂ, -cexp c = (-1) * cexp c by simp, mul_zpow, Finset.prod_mul_distrib]
  have hsgn : (∏ i, (-1 : ℂ)^e i) = 1 := by
    have hsum (S : Finset Idx) : ∏ i ∈ S, (-1 : ℂ)^e i = (-1)^(∑ i ∈ S, e i) := by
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
      _ = (π * I * (τ : ℂ)) * ∑ i, (e i : ℂ) * (bernoulliFun 2 ((label i : ℝ)/191) : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ by ring)
      _ = _ := by rw [leading_sum e s ha]; push_cast; ring
  · unfold reduced
    let f := fun i : Fin 95 ↦ factorAt (i.val+1) (Function.Periodic.qParam 191 τ) ^ e (labelEquiv.symm i)
    exact (Finset.prod_congr rfl (fun i _ ↦ by simp [f, labelEquiv_spec]) :
      (∏ i, factorAt (label i) (Function.Periodic.qParam 191 τ) ^ e i) = ∏ i, f (labelEquiv i)).trans
      (Equiv.prod_comp labelEquiv f)
end
end X1191.SiegelEulerIdentity
