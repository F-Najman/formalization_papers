import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
The degree calculation for van Hoeij–Smith's prime-level upper bound
(arXiv:2004.13644v2, §5), used in Remark 3.6.
-/

open Filter Finset
open scoped BigOperators Topology

namespace TheoremTwelve
namespace VanHoeijSmith

noncomputable section

/-- The order profile for the quotient of modular units in §5. -/
def orderProfile (t : ℝ) : ℝ :=
  7 * min t (1 / 7) + 7 * min t (2 / 7) + 7 * min t (3 / 7) -
  8 * min t (1 / 8) - 4 * min t (1 / 4) - 8 * min t (3 / 8) - 2 * t

/-- The positive part of the order profile on the half interval, extended by zero. -/
def positiveProfile (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then max 0 (orderProfile t) else 0

/-- A piecewise linear function with a single change of slope. -/
private def hinge (a t : ℝ) : ℝ := max 0 (t - a)

set_option maxHeartbeats 3000000 in
private theorem positiveProfile_eq (t : ℝ) (ht : 0 ≤ t) :
    positiveProfile t =
      4 * hinge (1 / 4) t - 7 * hinge (2 / 7) t + 3 * hinge (1 / 3) t +
      5 * hinge (2 / 5) t - 7 * hinge (3 / 7) t + 2 * hinge (1 / 2) t := by
  simp only [positiveProfile, orderProfile, hinge, min_def, max_def]
  repeat' first | linarith | split

private theorem positiveProfile_zero : positiveProfile 0 = 0 := by
  norm_num [positiveProfile, orderProfile, min_def, max_def]

/-- The degree sum (B_1) from §5, using zeros to extend its range of summation. -/
def degreeSum (N : ℕ) : ℝ :=
  ∑ c ∈ range (N + 1), (N : ℝ) * positiveProfile ((c : ℝ) / N)

private theorem scale_hinge (N : ℕ) (hN : 0 < N) (a c : ℝ) :
    (N : ℝ) * hinge a (c / N) = hinge ((N : ℝ) * a) c := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [hinge, mul_max_of_nonneg _ _ hn.le, mul_zero]
  congr 1
  field_simp

private theorem degreeSum_eq_hinges (N : ℕ) (hN : 0 < N) :
    degreeSum N =
      4 * (∑ c ∈ range (N+1), hinge ((N : ℝ) * (1/4)) c) -
      7 * (∑ c ∈ range (N+1), hinge ((N : ℝ) * (2/7)) c) +
      3 * (∑ c ∈ range (N+1), hinge ((N : ℝ) * (1/3)) c) +
      5 * (∑ c ∈ range (N+1), hinge ((N : ℝ) * (2/5)) c) -
      7 * (∑ c ∈ range (N+1), hinge ((N : ℝ) * (3/7)) c) +
      2 * (∑ c ∈ range (N+1), hinge ((N : ℝ) * (1/2)) c) := by
  unfold degreeSum
  conv_rhs =>
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [positiveProfile_eq _ (by positivity)]
  simp only [mul_add, mul_sub]
  rw [mul_left_comm (N : ℝ) 4, mul_left_comm (N : ℝ) 7,
    mul_left_comm (N : ℝ) 3, mul_left_comm (N : ℝ) 5,
    mul_left_comm (N : ℝ) 7, mul_left_comm (N : ℝ) 2]
  simp only [scale_hinge N hN]

private theorem sum_hinge (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hqn : q ≤ n) :
    (∑ c ∈ range (n+1), hinge q c) =
      ((n : ℝ) - q)^2 / 2 + ((n : ℝ) - q) / 2 +
        (Int.fract q * (1 - Int.fract q)) / 2 := by
  let j := ⌊q⌋₊
  have hj : (j : ℝ) ≤ q := Nat.floor_le hq
  have hqj : q < (j : ℝ) + 1 := Nat.lt_floor_add_one q
  have hjn : j ≤ n := by exact_mod_cast hj.trans hqn
  have hfloor : ⌊q⌋ = j := by
    exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hj, by exact_mod_cast hqj⟩
  have hsum (k : ℕ) :
      (∑ c ∈ range (j + k + 1), hinge q c) =
        (k : ℝ) * ((k : ℝ) + 1) / 2 - (k : ℝ) * (q - j) := by
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul, zero_div, sub_self]
      apply Finset.sum_eq_zero
      intro c hc
      have h : c ≤ j := by simpa using mem_range.mp hc
      exact max_eq_left (sub_nonpos.mpr <| (Nat.cast_le.mpr h).trans hj)
    | succ k ih =>
      rw [show j + (k + 1) + 1 = (j + k + 1) + 1 by omega, sum_range_succ, ih]
      have h : q ≤ ((j + k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show hinge q (↑(j + k + 1) : ℝ) = _ by exact max_eq_right (sub_nonneg.mpr h)]
      push_cast
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  rw [hsum, Int.fract, hfloor]
  push_cast
  ring

private def remainder (q : ℝ) : ℝ := Int.fract q * (1 - Int.fract q) / 2

private theorem degreeSum_eq (N : ℕ) (hN : 0 < N) :
    degreeSum N =
      (11 : ℝ) * N^2 / 840 +
      (4 * remainder (N * (1/4)) - 7 * remainder (N * (2/7)) +
      3 * remainder (N * (1/3)) + 5 * remainder (N * (2/5)) -
      7 * remainder (N * (3/7)) + 2 * remainder (N * (1/2))) := by
  have hs (a : ℝ) (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
      (∑ c ∈ range (N+1), hinge ((N : ℝ) * a) c) =
        ((N : ℝ) - N*a)^2 / 2 + ((N : ℝ) - N*a) / 2 + remainder (N*a) := by
    exact sum_hinge N _ (mul_nonneg (by positivity) h₀)
      (mul_le_of_le_one_right (by positivity) h₁)
  rw [degreeSum_eq_hinges N hN, hs (1/4) (by norm_num) (by norm_num),
    hs (2/7) (by norm_num) (by norm_num), hs (1/3) (by norm_num) (by norm_num),
    hs (2/5) (by norm_num) (by norm_num), hs (3/7) (by norm_num) (by norm_num),
    hs (1/2) (by norm_num) (by norm_num)]
  ring

private theorem remainder_bounds (q : ℝ) : 0 ≤ remainder q ∧ remainder q ≤ 1/8 := by
  have h0 := Int.fract_nonneg q
  have h1 := Int.fract_lt_one q
  constructor
  · exact div_nonneg (mul_nonneg h0 (by linarith)) (by norm_num)
  · unfold remainder
    nlinarith [sq_nonneg (Int.fract q - 1/2)]

/-- The degree sum differs from its quadratic main term by a bounded amount. -/
theorem degreeSum_error (N : ℕ) (hN : 0 < N) :
    |degreeSum N - (11 : ℝ) * N^2 / 840| ≤ 7/4 := by
  rw [degreeSum_eq N hN, add_sub_cancel_left, abs_le]
  have h₁ := remainder_bounds (N * (1/4))
  have h₂ := remainder_bounds (N * (2/7))
  have h₃ := remainder_bounds (N * (1/3))
  have h₄ := remainder_bounds (N * (2/5))
  have h₅ := remainder_bounds (N * (3/7))
  have h₆ := remainder_bounds (N * (1/2))
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, h₅.1, h₅.2, h₆.1, h₆.2]

/-- The degree sum is positive once all four exponent labels are available. -/
theorem degreeSum_pos {N : ℕ} (hN : 17 ≤ N) : 0 < degreeSum N := by
  have h := (abs_le.mp (degreeSum_error N (by omega))).1
  have h17 : (17 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [sq_nonneg ((N : ℝ) - 17)]

/-- The normalized degree of the explicit test map tends to (11/840). -/
theorem tendsto_degreeSum_div : Tendsto (fun N : ℕ ↦ degreeSum N / ((N : ℝ)^2 - 1))
    atTop (𝓝 (11/840 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((7/4 + 11/840) / ε + 1)
  filter_upwards [eventually_ge_atTop (max 2 m)] with N hN
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast (le_max_right 2 m).trans hN
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_left 2 m).trans hN
  have hden : 0 < (N : ℝ)^2 - 1 := by nlinarith
  have hprod : (7/4 + 11/840 : ℝ) < ε * ((N : ℝ)^2 - 1) := by
    rw [mul_comm ε]
    apply (div_lt_iff₀ hε).mp
    nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) - 2 by linarith)
      (show 0 ≤ (N : ℝ) + 1 by linarith)]
  rw [Real.dist_eq]
  have hid : degreeSum N / ((N : ℝ)^2 - 1) - 11/840 =
      (degreeSum N - 11 * (N : ℝ)^2 / 840 + 11/840) / ((N : ℝ)^2 - 1) := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hden]
  apply (div_lt_iff₀ hden).mpr
  calc
    _ ≤ |degreeSum N - 11 * (N : ℝ)^2 / 840| + |(11/840 : ℝ)| := abs_add_le _ _
    _ ≤ 7/4 + 11/840 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 11/840)]
      exact add_le_add_left (degreeSum_error N (by omega)) _
    _ < ε * ((N : ℝ)^2 - 1) := hprod

/-- The upper asymptotic follows whenever the degree sum bounds gonality at all sufficiently
large prime levels. -/
theorem limsup_of_eventually_le_degreeSum
    (gonality : {N : ℕ // N.Prime} → ℕ)
    (hdeg : ∀ᶠ N in (comap Subtype.val atTop : Filter {N : ℕ // N.Prime}),
      (gonality N : ℝ) ≤ degreeSum N.val) :
    limsup (fun N : {N : ℕ // N.Prime} ↦ (gonality N : ℝ) / ((N.val : ℝ)^2 - 1))
      (comap Subtype.val atTop) ≤ 11/840 := by
  let f : Filter {N : ℕ // N.Prime} := comap Subtype.val atTop
  have htop : Tendsto (Subtype.val : {N : ℕ // N.Prime} → ℕ) f atTop := tendsto_comap
  have hle : ∀ᶠ N in f, (gonality N : ℝ) / ((N.val : ℝ)^2 - 1) ≤
      degreeSum N.val / ((N.val : ℝ)^2 - 1) := by
    filter_upwards [hdeg] with N hN
    have h2 : (2 : ℝ) ≤ N.val := by exact_mod_cast N.property.two_le
    exact div_le_div_of_nonneg_right hN (by nlinarith)
  have hlim := tendsto_degreeSum_div.comp htop
  have hf : NeBot f := by
    apply comap_neBot
    intro s hs
    obtain ⟨m, hm⟩ := eventually_atTop.mp hs
    obtain ⟨N, hN, hprime⟩ := Nat.exists_infinite_primes m
    exact ⟨⟨N, hprime⟩, hm N hN⟩
  have hc : f.IsCoboundedUnder (· ≤ ·)
      (fun N : {N : ℕ // N.Prime} ↦ (gonality N : ℝ) / ((N.val : ℝ)^2 - 1)) := by
    apply IsBoundedUnder.isCoboundedUnder_flip
    refine ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
    have h2 : (2 : ℝ) ≤ N.val := by exact_mod_cast N.property.two_le
    exact div_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have hb : f.IsBoundedUnder (· ≤ ·)
      (fun N : {N : ℕ // N.Prime} ↦ degreeSum N.val / ((N.val : ℝ)^2 - 1)) := by
    exact hlim.isBoundedUnder_le
  exact (limsup_le_limsup hle hc hb).trans_eq hlim.limsup_eq

/-- Exponents of the Siegel product representing (F_7/F_8) in the width convention
of van Hoeij–Smith, §6. The four labels are 1, 4, 7 and 8. -/
def exponents {p : ℕ} (i : Fin ((p-1)/2)) : ℤ :=
  -(if i.val = 0 then 1 else 0) + (if i.val = 3 then 1 else 0) +
  (if i.val = 6 then 1 else 0) - (if i.val = 7 then 1 else 0)

private theorem sum_exponents_mul {R : Type*} [Ring R] {p : ℕ} (hp : 17 ≤ p)
    (f : Fin ((p-1)/2) → R) :
    (∑ i, (exponents i : R) * f i) =
      -f ⟨0, by omega⟩ + f ⟨3, by omega⟩ + f ⟨6, by omega⟩ -
        f ⟨7, by omega⟩ := by
  classical
  simp only [exponents, Int.cast_neg, Int.cast_add, Int.cast_sub, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    show ∀ i : Fin ((p-1)/2), i.val = 0 ↔ i = ⟨0, by omega⟩ from fun i ↦ (@Fin.ext_iff _ i ⟨0, by omega⟩).symm,
    show ∀ i : Fin ((p-1)/2), i.val = 3 ↔ i = ⟨3, by omega⟩ from fun i ↦ (@Fin.ext_iff _ i ⟨3, by omega⟩).symm,
    show ∀ i : Fin ((p-1)/2), i.val = 6 ↔ i = ⟨6, by omega⟩ from fun i ↦ (@Fin.ext_iff _ i ⟨6, by omega⟩).symm,
    show ∀ i : Fin ((p-1)/2), i.val = 7 ↔ i = ⟨7, by omega⟩ from fun i ↦ (@Fin.ext_iff _ i ⟨7, by omega⟩).symm,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem exponents_sum {p : ℕ} (hp : 17 ≤ p) : ∑ i : Fin ((p-1)/2), exponents i = 0 := by
  simpa using sum_exponents_mul (R := ℤ) hp (fun _ ↦ 1)

theorem exponents_weighted_sum {p : ℕ} (hp : 17 ≤ p) :
    ∑ i : Fin ((p-1)/2), ((i.val + 1 : ℕ) : ℤ)^2 * exponents i = 0 := by
  have h := sum_exponents_mul (R := ℤ) hp (fun i ↦ ((i.val + 1 : ℕ) : ℤ)^2)
  simpa [mul_comm, Fin.val_mk] using h

theorem exponents_ne_zero {p : ℕ} (hp : 17 ≤ p) :
    (exponents (p := p)) ≠ 0 := by
  intro h
  have hh := congrFun h (⟨0, by omega⟩ : Fin ((p-1)/2))
  norm_num [exponents] at hh

private theorem bernoulli_fract_expand (x : ℝ) (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    bernoulliFun 2 (Int.fract x) =
      x^2 - x + 1/6 - 2 * (hinge 1 x + hinge 2 x + hinge 3 x + hinge 4 x) := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  have hF0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
  have hF4 : ⌊x⌋ ≤ 4 := by simpa using Int.floor_le_floor hx4
  simp only [bernoulliFun_two, Int.fract, hinge, max_def]
  interval_cases ⌊x⌋ <;> push_cast at hlo hhi ⊢ <;>
    (repeat' first | (solve | linarith only [hlo, hhi]) | split) <;> linarith

private theorem orderProfile_eq_bernoulli (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1/2) :
    (-bernoulliFun 2 (Int.fract t) + bernoulliFun 2 (Int.fract (4*t)) +
      bernoulliFun 2 (Int.fract (7*t)) - bernoulliFun 2 (Int.fract (8*t))) / 2 =
      orderProfile t := by
  rw [bernoulli_fract_expand t ht0 (by linarith),
    bernoulli_fract_expand (4*t) (by linarith) (by linarith),
    bernoulli_fract_expand (7*t) (by linarith) (by linarith),
    bernoulli_fract_expand (8*t) (by linarith) (by linarith)]
  simp only [hinge, orderProfile]
  rw [max_eq_left (show 4*t-2 ≤ 0 by linarith), max_eq_left (show 4*t-3 ≤ 0 by linarith),
    max_eq_left (show 4*t-4 ≤ 0 by linarith), max_eq_left (show 7*t-4 ≤ 0 by linarith),
    max_eq_left (show 8*t-4 ≤ 0 by linarith)]
  have scale (k a : ℝ) (hk : 0 < k) : max 0 (k*t-a) = k * (t - min t (a/k)) := by
    have hh : k * (t - a/k) = k*t-a := by field_simp
    calc
      max 0 (k*t-a) = k * max 0 (t-a/k) := by
        rw [mul_max_of_nonneg _ _ hk.le, mul_zero, hh]
      _ = _ := by
        congr 1
        by_cases hit : t ≤ a/k
        · rw [min_eq_left hit, max_eq_left (sub_nonpos.mpr hit), sub_self]
        · rw [min_eq_right (le_of_not_ge hit), max_eq_right (by linarith)]
  rw [max_eq_left (show t-1 ≤ 0 by linarith), max_eq_left (show t-2 ≤ 0 by linarith),
    max_eq_left (show t-3 ≤ 0 by linarith), max_eq_left (show t-4 ≤ 0 by linarith),
    scale 4 1 (by norm_num), scale 7 1 (by norm_num),
    scale 7 2 (by norm_num), scale 7 3 (by norm_num), scale 8 1 (by norm_num),
    scale 8 2 (by norm_num), scale 8 3 (by norm_num), show (2 / 8 : ℝ) = 1 / 4 by norm_num]
  ring

/-- The order profile is exactly the Bernoulli sum for the chosen exponent vector. -/
theorem wideBernoulli_eq {p : ℕ} (hp : 17 ≤ p) (c : Fin ((p-1)/2)) :
    ((p : ℝ) * ∑ k : Fin ((p-1)/2), (exponents k : ℝ) *
      (bernoulliFun 2 (Int.fract (((k.val + 1 : ℕ) : ℝ) * (c.val + 1 : ℕ) / p)) / 2)) =
      (p : ℝ) * orderProfile ((c.val + 1 : ℕ) / (p : ℝ)) := by
  rw [sum_exponents_mul hp]
  congr 1
  let t : ℝ := ((c.val + 1 : ℕ) : ℝ) / p
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ 1/2 := by
    have hc : 2 * (c.val+1) ≤ p := by have := c.isLt; omega
    dsimp [t]
    apply (div_le_iff₀ (show (0 : ℝ) < p by positivity)).mpr
    have hc' : (2 : ℝ) * ((c.val+1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hc
    linarith
  have he := orderProfile_eq_bernoulli t ht0 ht
  norm_num only [zero_add, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_div_assoc]
  linear_combination he

private theorem positiveProfile_half : positiveProfile (1/2) = 0 := by
  norm_num [positiveProfile, orderProfile, min_def, max_def]

/-- Restrict the extended sum to the positive labels up to, but excluding, (p/2). -/
theorem degreeSum_eq_label_sum {p : ℕ} (hp : 0 < p) :
    degreeSum p = ∑ c : Fin ((p-1)/2),
      max ((p : ℝ) * orderProfile ((c.val + 1 : ℕ) / (p : ℝ))) 0 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  let f (c : ℕ) : ℝ := (p : ℝ) * positiveProfile ((c : ℝ) / p)
  have hsub : range ((p-1)/2+1) ⊆ range (p+1) := range_mono (by omega)
  change ∑ c ∈ range (p+1), f c = _
  rw [← Finset.sum_subset hsub]
  · rw [sum_range_succ', show f 0 = 0 by simp [f, positiveProfile_zero], add_zero,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : (2 : ℝ) * (c.val+1 : ℕ) ≤ p := by
      exact_mod_cast (show 2 * (c.val+1) ≤ p by have := c.isLt; omega)
    have h : ((c.val+1 : ℕ) : ℝ)/p ≤ 1/2 :=
      (div_le_iff₀ hpR).mpr (by linarith)
    simp only [f, positiveProfile, ite_eq_left h, mul_max_of_nonneg _ _ hpR.le,
      mul_zero, max_comm]
  · intro c hc hnot
    have hc' : (p : ℝ) ≤ 2 * (c : ℝ) := by
      exact_mod_cast (show p ≤ 2*c by
        have := mt mem_range.mpr hnot
        omega)
    have h : 1/2 ≤ (c : ℝ)/p := (le_div_iff₀ hpR).mpr (by linarith)
    rcases h.lt_or_eq with h | h
    · change (p : ℝ) * positiveProfile ((c : ℝ) / p) = 0
      rw [positiveProfile, ite_eq_right (not_le.mpr h), mul_zero]
    · change (p : ℝ) * positiveProfile ((c : ℝ) / p) = 0
      rw [← h, positiveProfile_half, mul_zero]

end

private def residueRemainder (N a b : ℕ) : ℚ :=
  let r : ℚ := ((N*a) % b : ℕ) / (b : ℚ)
  r * (1-r)/2

private theorem remainder_eq_residue (N a b : ℕ) :
    remainder ((N : ℝ) * ((a : ℝ)/(b : ℝ))) = (residueRemainder N a b : ℝ) := by
  rw [← mul_div_assoc, ← Nat.cast_mul, remainder, Int.fract_div_natCast_eq_div_natCast_mod]
  simp [residueRemainder]

private def residueError (N : ℕ) : ℚ :=
  4 * residueRemainder N 1 4 - 7 * residueRemainder N 2 7 +
  3 * residueRemainder N 1 3 + 5 * residueRemainder N 2 5 -
  7 * residueRemainder N 3 7 + 2 * residueRemainder N 1 2

private theorem residueRemainder_periodic (N a b : ℕ) (hb : b ∣ 420) :
    residueRemainder (N%420) a b = residueRemainder N a b := by
  have h : ((N % 420) * a) % b = (N*a) % b := calc
    _ = ((N%420)%b * (a%b)) % b := Nat.mul_mod _ _ _
    _ = (N%b * (a%b)) % b := by rw [Nat.mod_mod_of_dvd _ hb]
    _ = _ := (Nat.mul_mod _ _ _).symm
  simp only [residueRemainder, h]

private theorem residueError_periodic (N : ℕ) : residueError (N%420) = residueError N := by
  rw [residueError, residueError, residueRemainder_periodic N 1 4 (by decide),
    residueRemainder_periodic N 2 7 (by decide), residueRemainder_periodic N 1 3 (by decide),
    residueRemainder_periodic N 2 5 (by decide), residueRemainder_periodic N 3 7 (by decide),
    residueRemainder_periodic N 1 2 (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem residueError_coprime_bound :
    ∀ r : Fin 420, r.val.Coprime 420 → -(1 / 2 : ℚ) < residueError r.val ∧
      residueError r.val < 1 / 2 := by decide +kernel

/-- At each level coprime to 420, the degree sum lies strictly within one half of
the quadratic main term. -/
theorem degreeSum_coprime_error (N : ℕ) (hN : 0 < N) (hc : N.Coprime 420) :
    |degreeSum N - (11 : ℝ) * N^2 / 840| < 1/2 := by
  have hc' : (N%420).Coprime 420 := by
    change (N%420).gcd 420 = 1
    rwa [← Nat.gcd_rec, Nat.gcd_comm]
  have h : |residueError N| < 1/2 := by
    rw [← residueError_periodic]
    apply abs_lt.mpr
    exact residueError_coprime_bound ⟨N%420, Nat.mod_lt _ (by decide)⟩ hc'
  have hr : degreeSum N - (11 : ℝ) * N^2 / 840 = (residueError N : ℝ) := by
    rw [degreeSum_eq N hN, add_sub_cancel_left, residueError]
    simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      ← remainder_eq_residue, Nat.cast_ofNat, Nat.cast_one]
  rw [hr, ← Rat.cast_abs, ← show (((1/2 : ℚ) : ℝ)) = (1/2 : ℝ) by norm_num]
  exact Rat.cast_lt.mpr h

/-- If the finite sum is realized as an integral degree, it is the nearest integer to
the quadratic term in the coprime case. -/
theorem degreeSum_round_of_integer (N : ℕ) (hN : 0 < N) (hc : N.Coprime 420) (d : ℤ)
    (hd : (d : ℝ) = degreeSum N) : d = round ((11 : ℝ) * N^2 / 840) := by
  have h := abs_sub_lt_iff.mp (degreeSum_coprime_error N hN hc)
  rw [← hd] at h
  symm
  apply round_eq_iff.mpr
  exact ⟨by linarith [h.1], by linarith [h.2]⟩


private def integerOrder (N c : ℕ) : ℤ :=
  min (7 * (c : ℤ)) N + min (7 * (c : ℤ)) (2 * N) +
  min (7 * (c : ℤ)) (3 * N) - min (8 * (c : ℤ)) N -
  min (4 * (c : ℤ)) N - min (8 * (c : ℤ)) (3 * N) - 2 * c

private theorem cast_integerOrder {N : ℕ} (hN : 0 < N) (c : ℕ) :
    (integerOrder N c : ℝ) = (N : ℝ) * orderProfile ((c : ℝ) / N) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have aux (k a : ℝ) (hk : 0 < k) :
      (N : ℝ) * (k * min ((c : ℝ) / N) (a / k)) =
        min (k * (c : ℝ)) (a * (N : ℝ)) := by
    rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
    congr 1 <;> field_simp
  simp only [integerOrder, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_min,
    Int.cast_natCast, Int.cast_ofNat, orderProfile, mul_add, mul_sub]
  rw [aux 7 1 (by norm_num), aux 7 2 (by norm_num), aux 7 3 (by norm_num),
    aux 8 1 (by norm_num), aux 4 1 (by norm_num), aux 8 3 (by norm_num)]
  simp only [one_mul]
  field_simp

/-- The arithmetic degree sum has an integral value. -/
theorem degreeSum_eq_integer {N : ℕ} (hN : 0 < N) :
    ∃ d : ℤ, (d : ℝ) = degreeSum N := by
  refine ⟨∑ c : Fin ((N-1)/2), max (integerOrder N (c.val+1)) 0, ?_⟩
  rw [degreeSum_eq_label_sum hN, Int.cast_sum]
  simp only [Int.cast_max, cast_integerOrder hN, Int.cast_zero]

/-- At each positive level coprime to 420, the degree sum is the nearest integer to
the quadratic main term. -/
theorem degreeSum_eq_round {N : ℕ} (hN : 0 < N) (hc : N.Coprime 420) :
    degreeSum N = (round ((11 : ℝ) * N^2 / 840) : ℝ) := by
  obtain ⟨d, hd⟩ := degreeSum_eq_integer hN
  rw [← hd, degreeSum_round_of_integer N hN hc d hd]


#print axioms degreeSum_eq_round
#print axioms degreeSum_coprime_error
#print axioms degreeSum_round_of_integer
#print axioms wideBernoulli_eq
#print axioms degreeSum_eq_label_sum
#print axioms degreeSum_pos
#print axioms tendsto_degreeSum_div
#print axioms limsup_of_eventually_le_degreeSum

end VanHoeijSmith
end TheoremTwelve
