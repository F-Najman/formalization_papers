import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-! # Weight-uniform estimates for the numbers of Macaulay columns -/

namespace GonalityDensity

open Finset

/-- Positive exponents which balance unequal coordinate degree budgets up
to a factor two. No common multiple of the budgets is needed. -/
def sliceBalancingPower (L w : ℕ) := L / w + 1

theorem sliceBalancingPower_bounds {L w : ℕ} (hw : 0 < w) (hle : w ≤ L) :
    0 < sliceBalancingPower L w ∧ L ≤ sliceBalancingPower L w * w ∧
      sliceBalancingPower L w * w ≤ 2 * L := by
  unfold sliceBalancingPower
  have hdiv := Nat.mod_add_div L w
  have hmod := Nat.mod_lt L hw
  have hlo := Nat.div_mul_le_self L w
  rw [Nat.mul_comm w (L / w)] at hdiv
  rw [Nat.add_mul, Nat.one_mul]
  refine ⟨Nat.succ_pos _, ?_, ?_⟩ <;> omega

/-- Divide both critical-layer counts by the number of sheets away from
the retained variable. The cut count costs the product of the other
degree budgets and the low-monomial count costs one extra factor `L`.
For the degree in the retained variable one divides by the full number
of sheets instead, giving the product of all budgets. -/
theorem balanced_criticalLayer_column_counts {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : σ) (w : σ → ℕ) (L N C : ℕ) (hw : ∀ i, 0 < w i) (hL : ∀ i, w i ≤ L)
    (hN : Fintype.card σ + N ≤ C * L) :
    let n := Fintype.card σ
    let a := fun i ↦ sliceBalancingPower L (w i)
    let T := univ.erase v
    let E := ∏ i ∈ T, a i
    let W := ∏ i ∈ T, w i
    n.multichoose (N+1) ≤ E * (C ^ (n-1) * W) ∧
      (n+N).choose N ≤ E * (C ^ n * L * W) ∧
      (n+N).choose N ≤ (∏ i, a i) * (C ^ n * ∏ i, w i) := by
  classical
  intro n a T E W
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hrow (S : Finset σ) : L ^ S.card ≤ (∏ i ∈ S, a i) * ∏ i ∈ S, w i := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ ↦ (sliceBalancingPower_bounds (hw i) (hL i)).2.1
  have hT : T.card = n-1 := by simp [T,n]
  have hrest : L ^ (n-1) ≤ E * W := hT ▸ hrow T
  have hall : L ^ n ≤ (∏ i, a i) * ∏ i, w i := by simpa [n] using hrow univ
  have hcut : n.multichoose (N+1) ≤ (C*L)^(n-1) := by
    rw [Nat.multichoose_eq, show n + (N+1) - 1 = n+N by omega,
      ← Nat.choose_symm (show N+1 ≤ n+N by omega), show n+N-(N+1) = n-1 by omega]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hN _)
  have hlow : (n+N).choose N ≤ (C*L)^n := by
    rw [← Nat.choose_symm (show N ≤ n+N by omega), show n+N-N = n by omega]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hN _)
  rw [mul_pow] at hcut hlow
  refine ⟨hcut.trans ?_, hlow.trans ?_, hlow.trans ?_⟩
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (C^(n-1)) hrest
  · have hs : L^n ≤ L * (E*W) := by
      conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ']
      exact Nat.mul_le_mul_left L hrest
    simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (C^n) hs
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (C^n) hall

/-- The factor `C` in the preceding count depends only on the number of
fibre coordinates when each balanced equation has degree at most `2nL`. -/
theorem balanced_criticalLayer_cutoff {σ : Type*} [Fintype σ]
    (e : σ → ℕ) (L : ℕ) (hL : 0 < L)
    (he : ∀ i, e i ≤ 2 * Fintype.card σ * L) :
    Fintype.card σ + ∑ i, (e i - 1) ≤
      (Fintype.card σ + 2 * (Fintype.card σ)^2) * L := by
  let n := Fintype.card σ
  have hsum : ∑ i, (e i - 1) ≤ n * (2*n*L) := by
    simpa [n] using Finset.sum_le_sum (s := (univ : Finset σ)) (fun i _ ↦
      (Nat.sub_le (e i) 1).trans (he i))
  have hn : n ≤ n * L := by simpa using Nat.mul_le_mul_left n hL
  calc
    _ ≤ n*L + n*(2*n*L) := Nat.add_le_add hn hsum
    _ = _ := by dsimp [n]; ring

/-- Cancelling the finite cover degree gives separate budgets for the
parameter degrees, the retained-variable degree and the coefficient height.
The constants depend only on the common cutoff multiplier and the dimension. -/
theorem balanced_projection_estimates {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : σ) (w : σ → ℕ) (L N C : ℕ) (hw : ∀ i, 0 < w i) (hL : ∀ i, w i ≤ L)
    (hN : Fintype.card σ + N ≤ C * L) :
    let n := Fintype.card σ
    let a := fun i ↦ sliceBalancingPower L (w i)
    let T := univ.erase v
    let E := ∏ i ∈ T, a i
    let W := ∏ i ∈ T, w i
    let C₁ := n.multichoose (N+1)
    let C₀ := (n+N).choose N
    (∀ δ D : ℕ, E*D ≤ C₁*δ → D ≤ C^(n-1)*W*δ) ∧
      (∀ D : ℕ, E*a v*D ≤ C₀ → D ≤ C^n * ∏ i, w i) ∧
      ∀ H A B : ℝ, 0 ≤ A → 0 ≤ B →
        (E : ℝ)*H ≤ C₁*A + C₀*B →
        H ≤ (C : ℝ)^(n-1)*W*A + (C : ℝ)^n*L*W*B := by
  classical
  intro n a T E W C₁ C₀
  obtain ⟨hc,hl,hy⟩ := balanced_criticalLayer_column_counts v w L N C hw hL hN
  change C₁ ≤ E * (C ^ (n-1) * W) at hc
  change C₀ ≤ E * (C ^ n * L * W) at hl
  change C₀ ≤ (∏ i, a i) * (C ^ n * ∏ i, w i) at hy
  have ha (i : σ) : 0 < a i := (sliceBalancingPower_bounds (hw i) (hL i)).1
  have he : 0 < E := Finset.prod_pos fun i _ ↦ ha i
  have hfull : E * a v = ∏ i, a i := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  refine ⟨?_, ?_, ?_⟩
  · intro δ D hD
    apply Nat.le_of_mul_le_mul_left _ he
    calc E*D ≤ C₁*δ := hD
         _ ≤ (E * (C^(n-1)*W))*δ := Nat.mul_le_mul_right _ hc
         _ = _ := by ring
  · intro D hD
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos he (ha v))
    rw [hfull] at hD ⊢
    exact hD.trans hy
  · intro H A B hA hB hH
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < E by exact_mod_cast he)).mp
    have hc' : (C₁:ℝ) ≤ E*((C:ℝ)^(n-1)*W) := by exact_mod_cast hc
    have hl' : (C₀:ℝ) ≤ E*((C:ℝ)^n*L*W) := by exact_mod_cast hl
    exact hH.trans ((add_le_add (mul_le_mul_of_nonneg_right hc' hA)
      (mul_le_mul_of_nonneg_right hl' hB)).trans_eq (by ring))

end GonalityDensity

#print axioms GonalityDensity.balanced_criticalLayer_column_counts
#print axioms GonalityDensity.balanced_criticalLayer_cutoff

#print axioms GonalityDensity.balanced_projection_estimates
