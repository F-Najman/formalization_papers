import X1191.CuspOrders
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

/-! Logarithmic q-orders of the level-191 Siegel products in Lemma 4.2.
The limit is analytic; identifying it with a valuation of the algebraic modular
open is a separate comparison. Multipliers of absolute value one disappear. -/

open Filter Complex Matrix TauCeti.ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups Topology Real

namespace X1191.SiegelOrders
open CuspOrders

noncomputable section

def qLog (τ : ℍ) := Real.log ‖cexp (2 * π * I * (τ : ℂ))‖

def parameter (k : Idx) : Fin 2 → ℝ := ![(label k : ℝ) / 191, 0]

/-- The product in Tau Ceti's Siegel normalization (which may differ from
Streng's by a constant). -/
def product (e : Vector) (τ : ℍ) := ∏ k, siegelFunction (parameter k) τ ^ e k

private theorem log_order (r : Fin 2 → ℝ) (hr : ∀ m : Fin 2 → ℤ, r ≠ fun i ↦ (m i : ℝ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖siegelFunction r τ‖ / qLog τ) atImInfty
      (𝓝 (bernoulliFun 2 (Int.fract (r 0)) / 2)) := by
  let r' : Fin 2 → ℝ := ![Int.fract (r 0), r 1]
  let m : Fin 2 → ℤ := ![⌊r 0⌋, 0]
  have he : r = r' + fun i ↦ (m i : ℝ) := by
    ext i; fin_cases i <;> simp [r',m,Int.fract_add_floor]
  have h' : ∀ z : Fin 2 → ℤ, r' ≠ fun i ↦ (z i : ℝ) := by
    intro z hz
    apply hr (z+m)
    rw [he,hz]
    ext i
    simp
  have h := tendsto_log_norm_siegelFunction_div_log_norm_q
    (r := r') (Int.fract_nonneg _) (Int.fract_lt_one _) h'
  exact h.congr fun τ ↦ by
    change Real.log ‖siegelFunction r' τ‖ / qLog τ = Real.log ‖siegelFunction r τ‖ / qLog τ
    conv_rhs => rw [he, siegelFunction_add_intCast r' m τ.im_pos]
    simp [Complex.norm_exp]

private def row (k : Idx) (σ : SL(2,ℤ)) :=
  parameter k ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)

private theorem row_apply (k : Idx) (σ : SL(2,ℤ)) (j : Fin 2) :
    row k σ j = (label k : ℝ) * σ 0 j / 191 := by
  simp [row, parameter, vecMul, dotProduct, Fin.sum_univ_two, mul_div_right_comm]

private theorem label_bounds : ∀ k : Idx, 0 < label k ∧ label k < 191 := by decide +kernel

private theorem row_nonintegral (k : Idx) (σ : SL(2,ℤ)) :
    ∀ m : Fin 2 → ℤ, row k σ ≠ fun i ↦ (m i : ℝ) := by
  intro m hm
  have hmul (j : Fin 2) : (label k : ℤ) * σ 0 j = 191 * m j := by
    have he := congrFun hm j
    rw [row_apply] at he
    exact_mod_cast (show (label k : ℝ) * σ 0 j = 191 * (m j : ℝ) by linarith)
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by simpa only [det_fin_two] using σ.det_coe
  have hd : 191 ∣ (label k : ℤ) := by
    refine ⟨m 0 * σ 1 1 - m 1 * σ 1 0, ?_⟩
    linear_combination (σ 1 1) * hmul 0 - (σ 1 0) * hmul 1 - (label k : ℤ) * hdet
  obtain ⟨hl,hu⟩ := label_bounds k
  omega

/-- A product of the Siegel generators has no zero or pole in the upper half-plane. -/
theorem product_ne_zero (e : Vector) (τ : ℍ) : product e τ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  apply zpow_ne_zero
  apply siegelFunction_ne_zero _ τ.im_pos
  simpa [row] using row_nonintegral k (1 : SL(2,ℤ))

/-- Logarithmic order in q at σ∞, for every integral exponent vector. -/
theorem product_log_order (e : Vector) (σ : SL(2,ℤ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖product e (σ • τ)‖ / qLog τ) atImInfty
      (𝓝 (∑ k, (e k : ℝ) * (bernoulliFun 2
        (Int.fract ((label k : ℝ) * σ 0 0 / 191)) / 2))) := by
  have hl (k : Idx) := (log_order (row k σ) (row_nonintegral k σ)).const_mul (e k : ℝ)
  simp_rw [row_apply] at hl
  apply (tendsto_finsetSum Finset.univ fun k _ ↦ hl k).congr
  intro τ
  change (∑ k, (e k : ℝ) * (Real.log ‖siegelFunction (row k σ) τ‖ / qLog τ)) = _
  have hnorm (k : Idx) : ‖siegelFunction (parameter k) ↑(σ • τ)‖ = ‖siegelFunction (row k σ) τ‖ := by
    rw [siegelFunction_smul_eq_etaMultiplier_sq_mul, norm_mul, norm_pow, norm_etaMultiplier]
    simp [row]
  unfold product
  rw [norm_prod]
  simp_rw [norm_zpow, hnorm]
  rw [Real.log_prod (fun k _ ↦ zpow_ne_zero _ (norm_ne_zero_iff.mpr
    (siegelFunction_ne_zero (row_nonintegral k σ) τ.im_pos))), Finset.sum_div]
  simp only [Real.log_zpow, mul_div_assoc]

private theorem fract_div (n : ℤ) :
    Int.fract ((n : ℝ) / 191) = ((n % 191 : ℤ) : ℝ) / 191 := by
  have hd : n % 191 + 191 * (n / 191) = n := Int.emod_add_mul_ediv n 191
  have hreal : ((n % 191 : ℤ) : ℝ) + 191 * (↑(n / 191) : ℝ) = (n : ℝ) := by exact_mod_cast hd
  rw [show (n : ℝ) / 191 = (↑(n % 191) : ℝ) / 191 + ↑(n / 191) by linarith,
    Int.fract_add_intCast]
  apply Int.fract_eq_self.mpr
  have hn := Int.emod_nonneg n (by decide : (191 : ℤ) ≠ 0)
  have hb := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 191)
  constructor
  · positivity
  · apply (div_lt_one (by norm_num : (0 : ℝ) < 191)).mpr
    exact_mod_cast hb

private def coefficient (x : ℤ) : ℤ :=
  6 * (x % 191) * (x % 191 - 191) + 191 ^ 2

set_option maxRecDepth 100000 in
private theorem label_matrix : ∀ k c : Idx,
    coefficient (label k * (label c : ℤ)) = kernel (c+k) ∧
    coefficient (label k * (-(label c : ℤ))) = kernel (c+k) := by decide +kernel

private theorem bernoulli_coefficient (k : Idx) (a : ℤ) :
    2292 * 191 * (bernoulliFun 2 (Int.fract ((label k : ℝ) * a / 191)) / 2) =
      (coefficient (label k * a) : ℝ) := by
  rw [show (label k : ℝ) * a = (↑((label k : ℤ) * a) : ℝ) by push_cast; rfl,
    fract_div, bernoulliFun_two]
  simp only [coefficient, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  ring

/-- Lemma 4.2(b) in logarithmic form, for both signs of every nonzero cusp class.
The denominator is the logarithm of the absolute value of the width-191
local parameter. -/
theorem wide_cusp_order (e : Vector) (s : ℤ) (ha : Admissible e s) (σ : SL(2,ℤ)) (c : Idx)
    (hc : (σ 0 0) ≡ (label c : ℤ) [ZMOD 191] ∨ (σ 0 0) ≡ -(label c : ℤ) [ZMOD 191]) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖product e (σ • τ)‖ / (qLog τ / 191)) atImInfty
      (𝓝 (orderAt e c : ℝ)) := by
  have hcoef (k : Idx) : coefficient (label k * σ 0 0) = kernel (c+k) := by
    rcases hc with h | h
    · exact (congrArg (fun z : ℤ ↦ 6*z*(z-191) + 191^2) (h.mul_left (label k))).trans (label_matrix k c).1
    · exact (congrArg (fun z : ℤ ↦ 6*z*(z-191) + 191^2) (h.mul_left (label k))).trans (label_matrix k c).2
  have hval : (191 : ℝ) * ∑ k, (e k : ℝ) * (bernoulliFun 2
      (Int.fract ((label k : ℝ) * σ 0 0 / 191)) / 2) = (orderAt e c : ℝ) := by
    have hh : 2292 * (191 * ∑ k, (e k : ℝ) * (bernoulliFun 2
        (Int.fract ((label k : ℝ) * σ 0 0 / 191)) / 2)) = (scaledOrder e c : ℝ) := by
      rw [← mul_assoc, Finset.mul_sum]
      simp only [scaledOrder, Int.cast_sum, Int.cast_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [← hcoef, ← bernoulli_coefficient]
      ring
    rw [scaledOrder_eq e s ha c, Int.cast_mul, Int.cast_ofNat] at hh
    linarith
  rw [← hval]
  apply ((product_log_order e σ).const_mul (191 : ℝ)).congr
  intro τ
  dsimp
  ring

/-- Lemma 4.2(c) in logarithmic form at every width-one cusp. -/
theorem narrow_cusp_order (e : Vector) (s : ℤ) (ha : Admissible e s) (σ : SL(2,ℤ))
    (hc : (191 : ℤ) ∣ σ 0 0) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖product e (σ • τ)‖ / qLog τ) atImInfty (𝓝 (s : ℝ)) := by
  have hterm (k : Idx) : bernoulliFun 2 (Int.fract ((label k : ℝ) * σ 0 0 / 191)) / 2 =
      1 / 12 := by
    obtain ⟨n,hn⟩ := hc
    rw [hn]
    have hz : (label k : ℝ) * (↑(191 * n : ℤ) : ℝ) / 191 = (↑((label k : ℤ) * n) : ℝ) := by
      push_cast
      ring
    rw [hz, Int.fract_intCast, bernoulliFun_two]
    norm_num
  have hsum : (∑ k, (e k : ℝ)) = 12 * (s : ℝ) := by exact_mod_cast ha.1
  simpa only [hterm, ← Finset.sum_mul, hsum, show 12 * (s : ℝ) * (1 / 12) = s by ring] using
    product_log_order e σ

#print axioms wide_cusp_order
#print axioms narrow_cusp_order
#print axioms product_log_order
end
end X1191.SiegelOrders
