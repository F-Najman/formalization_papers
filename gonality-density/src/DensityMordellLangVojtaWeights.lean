import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Integer weights in the higher-dimensional Vojta inequality

This formalizes the numerical weight selection in Gaël Rémond,
*Inégalité de Vojta en dimension supérieure*, Lemma 3.1.
-/

open Finset
open scoped InnerProductSpace

namespace GonalityDensity

noncomputable section

private def roundNonnegative (t : ℝ) : ℕ := ⌊t + 1 / 2⌋₊

private theorem roundNonnegative_ge (C : ℕ) {t : ℝ} (h : (C : ℝ) ≤ t) :
    C ≤ roundNonnegative t :=
  Nat.le_floor (by linarith)

private theorem abs_roundNonnegative_sub {t : ℝ} (ht : 0 ≤ t) :
    |(roundNonnegative t : ℝ) - t| ≤ 1 / 2 := by
  have h₁ := Nat.floor_le (show 0 ≤ t + 1 / 2 by linarith)
  have h₂ := Nat.lt_floor_add_one (t + 1 / 2)
  change (roundNonnegative t : ℝ) ≤ t + 1 / 2 at h₁
  change t + 1 / 2 < (roundNonnegative t : ℝ) + 1 at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For two nearby directions with rapidly increasing norms, nearest-integer
scaling gives both a lower norm bound and an upper bound for the weighted difference. -/
theorem vojta_rounding_pair (x y : E) {c C : ℝ} {s : ℕ}
    (hc : 0 < c) (hC : 1 ≤ C) (hcc : c ≤ 16 * C ^ 2)
    (hx : 0 < ‖x‖) (hgrowth : C * ‖x‖ ≤ ‖y‖) (hs : C ≤ (s : ℝ))
    (hround : |(s : ℝ) - ‖y‖ / ‖x‖| ≤ 1 / 2)
    (hangle : (1 - 1 / c) * ‖x‖ * ‖y‖ ≤ ⟪x, y⟫_ℝ) :
    (1 - 1 / (2 * C)) * ‖(s : ℝ) • x‖ ≤ ‖y‖ ∧
      ‖(s : ℝ) • x - y‖ ^ 2 ≤
        (4 / c) * (‖(s : ℝ) • x‖ ^ 2 + ‖y‖ ^ 2) := by
  let A := ‖x‖
  let B := ‖y‖
  let S := (s : ℝ) * A
  have hA : 0 < A := hx
  have hB : 0 ≤ B := norm_nonneg y
  have hCpos : 0 < C := by linarith
  have hS : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) hA.le
  have hNormS : ‖(s : ℝ) • x‖ = S := by
    rw [norm_smul, Real.norm_natCast]
  have hErr : |S - B| ≤ A / 2 := by
    have hEq : S - B = ((s : ℝ) - B / A) * A := by
      dsimp only [S]
      field_simp [hA.ne']
    rw [hEq, abs_mul, abs_of_pos hA]
    calc
      _ ≤ (1 / 2) * A := mul_le_mul_of_nonneg_right hround hA.le
      _ = A / 2 := by ring
  have hAhalf : A / 2 ≤ S / (2 * C) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * C)).2
    have h := mul_le_mul_of_nonneg_right hs hA.le
    change C * A ≤ S at h
    linarith only [h]
  have hSsub : S - B ≤ A / 2 := (abs_le.mp hErr).2
  have hBsub : B - S ≤ A / 2 := by linarith only [(abs_le.mp hErr).1]
  have hLower : (1 - 1 / (2 * C)) * S ≤ B := by
    have hEq : (1 - 1 / (2 * C)) * S = S - S / (2 * C) := by ring
    rw [hEq]
    linarith only [hAhalf, hSsub]
  have hBupper : B ≤ 2 * S := by
    have hOne : 1 ≤ (s : ℝ) := hC.trans hs
    have hA_le_S : A ≤ S := by
      exact (one_mul A) ▸ mul_le_mul_of_nonneg_right hOne hA.le
    linarith only [hBsub, hA_le_S, hA]
  have hErrSq : (S - B) ^ 2 ≤ (4 / c) * B ^ 2 := by
    have hstep₁ : (S - B) ^ 2 ≤ (A / 2) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (S - B)) hErr 2
      simpa only [sq_abs] using h
    have hHalf : A / 2 ≤ (1 / (2 * C)) * B := by
      rw [div_mul_eq_mul_div, one_mul]
      apply (le_div_iff₀ (by positivity : 0 < 2 * C)).2
      change C * A ≤ B at hgrowth
      linarith only [hgrowth]
    have hstep₂ : (A / 2) ^ 2 ≤ ((1 / (2 * C)) * B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hHalf 2
    have hCoeff : (1 / (2 * C)) ^ 2 ≤ 4 / c := by
      rw [div_pow, one_pow]
      apply (div_le_div_iff₀ (by positivity) hc).2
      nlinarith only [hcc]
    calc
      _ ≤ (A / 2) ^ 2 := hstep₁
      _ ≤ ((1 / (2 * C)) * B) ^ 2 := hstep₂
      _ = (1 / (2 * C)) ^ 2 * B ^ 2 := mul_pow _ _ _
      _ ≤ (4 / c) * B ^ 2 := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg B)
  have hMixed : (2 / c) * S * B ≤ (4 / c) * S ^ 2 := by
    calc
      _ ≤ (2 / c) * S * (2 * S) :=
        mul_le_mul_of_nonneg_left hBupper (by positivity)
      _ = _ := by ring
  have hAngleBound :
      S ^ 2 - 2 * ((s : ℝ) * ⟪x, y⟫_ℝ) + B ^ 2 ≤
        (S - B) ^ 2 + (2 / c) * S * B := by
    have h := mul_le_mul_of_nonneg_left hangle
      (show 0 ≤ 2 * (s : ℝ) by positivity)
    change 2 * (s : ℝ) * ((1 - 1 / c) * A * B) ≤
      2 * (s : ℝ) * ⟪x, y⟫_ℝ at h
    calc
      _ ≤ S ^ 2 - (2 * (s : ℝ) * ((1 - 1 / c) * A * B)) + B ^ 2 := by
        have hh : 2 * (s : ℝ) * ((1 - 1 / c) * A * B) ≤ 2 * ((s : ℝ) * ⟪x, y⟫_ℝ) := by
          simpa only [mul_assoc] using h
        exact add_le_add_left (sub_le_sub_left hh (S ^ 2)) (B ^ 2)
      _ = _ := by dsimp only [S]; ring
  constructor
  · rwa [hNormS]
  · rw [norm_sub_sq_real, real_inner_smul_left, hNormS]
    calc
      _ ≤ (S - B) ^ 2 + (2 / c) * S * B := hAngleBound
      _ ≤ (4 / c) * B ^ 2 + (4 / c) * S ^ 2 := add_le_add hErrSq hMixed
      _ = (4 / c) * (S ^ 2 + B ^ 2) := by ring

private def tailWeight (n : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ j ∈ Ico i n, s j

private theorem tailWeight_step {n i : ℕ} (s : ℕ → ℕ) (hi : i < n) :
    tailWeight n s i = s i * tailWeight n s (i + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot hi s

private theorem tailWeight_pos {n : ℕ} {s : ℕ → ℕ} (hs : ∀ i < n, 0 < s i) (i : ℕ) :
    0 < tailWeight n s i :=
  Finset.prod_pos fun j hj => hs j (Finset.mem_Ico.mp hj).2

set_option maxHeartbeats 400000 in
/-- Rémond's integer weights for a tuple with adjacent norm ratios at least `C`
and adjacent directions close enough. The two sums on the left count the
first and last terms once and the interior terms twice. -/
theorem exists_vojta_weights (n C : ℕ) (c : ℝ) (x : ℕ → E)
    (hc : 0 < c) (hC : 0 < C) (hcc : c ≤ 16 * (C : ℝ) ^ 2)
    (hx : ∀ i ≤ n, 0 < ‖x i‖)
    (hgrowth : ∀ i < n, (C : ℝ) * ‖x i‖ ≤ ‖x (i + 1)‖)
    (hangle : ∀ i < n,
      (1 - 1 / c) * ‖x i‖ * ‖x (i + 1)‖ ≤ ⟪x i, x (i + 1)⟫_ℝ) :
    ∃ a : ℕ → ℕ, a n = 1 ∧ (∀ i ≤ n, 0 < a i) ∧
      (∀ i < n, (C : ℝ) ≤ (a i : ℝ) / (a (i + 1) : ℝ)) ∧
      (∀ i < n, |(a i : ℝ) / (a (i + 1) : ℝ) - ‖x (i + 1)‖ / ‖x i‖| ≤ 1 / 2) ∧
      (∀ i ≤ n, (1 - 1 / (2 * (C : ℝ))) ^ i * ‖(a 0 : ℝ) • x 0‖ ≤
        ‖(a i : ℝ) • x i‖) ∧
      (c / 4) *
        (∑ i ∈ range n, ‖(a i : ℝ) • x i - (a (i + 1) : ℝ) • x (i + 1)‖ ^ 2) ≤
        ∑ i ∈ range n, (‖(a i : ℝ) • x i‖ ^ 2 + ‖(a (i + 1) : ℝ) • x (i + 1)‖ ^ 2) := by
  let s := fun i : ℕ => roundNonnegative (‖x (i + 1)‖ / ‖x i‖)
  let a := tailWeight n s
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hsz (i : ℕ) (hi : i < n) : C ≤ s i := by
    apply roundNonnegative_ge
    exact (le_div_iff₀ (hx i hi.le)).2 (hgrowth i hi)
  have hap (i : ℕ) : 0 < a i :=
    tailWeight_pos (fun j hj => hC.trans_le (hsz j hj)) i
  have hRatio (i : ℕ) (hi : i < n) :
      (a i : ℝ) / (a (i + 1) : ℝ) = (s i : ℝ) := by
    apply (div_eq_iff (by exact_mod_cast (hap (i + 1)).ne')).2
    exact_mod_cast tailWeight_step s hi
  have hround (i : ℕ) : |(s i : ℝ) - ‖x (i + 1)‖ / ‖x i‖| ≤ 1 / 2 :=
    abs_roundNonnegative_sub (by positivity)
  have hPair (i : ℕ) (hi : i < n) := vojta_rounding_pair (x i) (x (i + 1))
    hc hC₁ hcc (hx i hi.le) (hgrowth i hi) (by exact_mod_cast hsz i hi)
    (hround i) (hangle i hi)
  have haComp (i : ℕ) (hi : i < n) :
      (a i : ℝ) • x i = (a (i + 1) : ℝ) • ((s i : ℝ) • x i) := by
    rw [smul_smul, mul_comm]
    exact congrArg (fun q : ℝ => q • x i) (by exact_mod_cast tailWeight_step s hi)
  have hAd (i : ℕ) : 0 ≤ (a i : ℝ) := Nat.cast_nonneg _
  have hNorm (i : ℕ) (z : E) : ‖(a i : ℝ) • z‖ = (a i : ℝ) * ‖z‖ := by
    rw [norm_smul, Real.norm_natCast]
  refine ⟨a, ?_, fun i _ => hap i, ?_, ?_, ?_, ?_⟩
  · simp [a, tailWeight]
  · intro i hi
    rw [hRatio i hi]
    exact_mod_cast hsz i hi
  · intro i hi
    rw [hRatio i hi]
    exact hround i
  · have hδ : (0 : ℝ) ≤ 1 - 1 / (2 * (C : ℝ)) := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity)]
      linarith only [hC₁]
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < n := hi
      have h := mul_le_mul_of_nonneg_left (hPair i hi').1 (hAd (i + 1))
      calc
        _ = (1 - 1 / (2 * (C : ℝ))) *
             ((1 - 1 / (2 * (C : ℝ))) ^ i * ‖(a 0 : ℝ) • x 0‖) := by
          rw [pow_succ]; ring
        _ ≤ (1 - 1 / (2 * (C : ℝ))) * ‖(a i : ℝ) • x i‖ :=
          mul_le_mul_of_nonneg_left (ih hi'.le) hδ
        _ ≤ ‖(a (i + 1) : ℝ) • x (i + 1)‖ := by
          rw [haComp i hi', hNorm, hNorm]
          simpa only [mul_left_comm] using h
  · have hsum :
        (∑ i ∈ range n, ‖(a i : ℝ) • x i - (a (i + 1) : ℝ) • x (i + 1)‖ ^ 2) ≤
        (4 / c) *
          (∑ i ∈ range n, (‖(a i : ℝ) • x i‖ ^ 2 + ‖(a (i + 1) : ℝ) • x (i + 1)‖ ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      rw [haComp i hi', ← smul_sub, hNorm, hNorm, hNorm, mul_pow, mul_pow, mul_pow]
      calc
        _ ≤ (a (i + 1) : ℝ) ^ 2 *
            ((4 / c) * (‖(s i : ℝ) • x i‖ ^ 2 + ‖x (i + 1)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hPair i hi').2 (sq_nonneg _)
        _ = _ := by ring
    have h := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ c / 4)
    rw [← mul_assoc, div_mul_div_comm, mul_comm c, div_self (by positivity : 4 * c ≠ 0),
      one_mul] at h
    exact h

end
end GonalityDensity

#print axioms GonalityDensity.vojta_rounding_pair
#print axioms GonalityDensity.exists_vojta_weights
