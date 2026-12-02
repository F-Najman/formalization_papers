import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Strata

/-! # Norms of the Tate x-coordinate at odd-level annulus parameters -/

open TauCeti

namespace IgusaTameGenus

section Tate

variable {L : Type*} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]

private theorem norm_tateUniformizationX_of_square (q u : Lˣ)
    (hu : ‖(u : L)‖ < 1) (hq : ‖(q : L)‖ < ‖(u : L)‖ ^ 2) :
    ‖tateUniformizationX q u‖ = ‖(u : L)‖ := by
  have hu₀ : 0 < ‖(u : L)‖ := norm_pos_iff.mpr u.ne_zero
  have hqu : ‖(q : L)‖ < ‖(u : L)‖ := by
    exact hq.trans_le (by simpa [pow_two] using mul_le_of_le_one_left hu₀.le hu.le)
  have hq₀ : 0 < ‖(q : L)‖ := norm_pos_iff.mpr q.ne_zero
  have hq₁ : ‖(q : L)‖ < 1 := hqu.trans hu
  have huq : ‖(u : L)‖ < ‖(q : L)‖⁻¹ :=
    hu.trans ((one_lt_inv₀ hq₀).mpr hq₁)
  have htail : ‖tateUniformizationX q u - u / (1 - u) ^ 2‖ < ‖(u : L)‖ := by
    apply (norm_tateUniformizationX_sub_le q u hqu huq).trans_lt
    apply max_lt
    · exact mul_lt_of_lt_one_left hu₀ hq₁
    · exact (div_lt_iff₀ hu₀).mpr (by simpa [pow_two] using hq)
  have hmain := norm_div_one_sub_pow (u : L) hu 2
  rw [← hmain]
  apply (IsUltrametricDist.norm_eq_of_norm_sub_lt_left ?_).symm
  rw [norm_sub_rev, hmain]
  exact htail

/-- At a strict annulus parameter of exponent `a` with `2a ≠ N`, the absolute
value of the Tate first coordinate is the base radius to the distance from zero
in the cyclic group of order `N`. -/
theorem norm_tateUniformizationX_of_ramified_exponent (q u : Lˣ) {r : ℝ} {a N : ℕ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 0 < a) (haN : a < N) (hhalf : 2 * a ≠ N)
    (hq : ‖(q : L)‖ = r ^ N) (hu : ‖(u : L)‖ = r ^ a) :
    ‖tateUniformizationX q u‖ = r ^ min a (N - a) := by
  by_cases h : 2 * a < N
  · rw [min_eq_left (by omega), ← hu]
    apply norm_tateUniformizationX_of_square
    · rw [hu]
      exact pow_lt_one₀ hr₀.le hr₁ ha.ne'
    · rw [hu, hq, ← pow_mul, Nat.mul_comm]
      exact pow_lt_pow_right_of_lt_one₀ hr₀ hr₁ h
  · have hlt : 2 * (N - a) < N := by omega
    let v := q * u⁻¹
    have hv : ‖(v : L)‖ = r ^ (N - a) := by
      rw [show (v : L) = (q : L) * (u : L)⁻¹ by simp [v], norm_mul, norm_inv,
        ← div_eq_mul_inv, hu, hq]
      apply (div_eq_iff (pow_ne_zero _ hr₀.ne')).mpr
      rw [← pow_add, Nat.sub_add_cancel haN.le]
    have hx : tateUniformizationX q v = tateUniformizationX q u := by simp [v]
    rw [min_eq_right (by omega), ← hv, ← hx]
    apply norm_tateUniformizationX_of_square
    · rw [hv]
      exact pow_lt_one₀ hr₀.le hr₁ (by omega)
    · rw [hv, hq, ← pow_mul, Nat.mul_comm]
      exact pow_lt_pow_right_of_lt_one₀ hr₀ hr₁ hlt

/-- An unequal pair of nonzero distances gives the smaller distance as the
exponent of the difference of Tate first coordinates. -/
theorem norm_tateUniformizationX_sub_of_ramified_exponents (q u v : Lˣ)
    {r : ℝ} {a b N : ℕ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (ha : 0 < a) (haN : a < N) (haHalf : 2 * a ≠ N)
    (hb : 0 < b) (hbN : b < N) (hbHalf : 2 * b ≠ N)
    (hne : min a (N - a) ≠ min b (N - b))
    (hq : ‖(q : L)‖ = r ^ N) (hu : ‖(u : L)‖ = r ^ a) (hv : ‖(v : L)‖ = r ^ b) :
    ‖tateUniformizationX q u - tateUniformizationX q v‖ =
      r ^ min (min a (N - a)) (min b (N - b)) := by
  have hx := norm_tateUniformizationX_of_ramified_exponent q u hr₀ hr₁ ha haN haHalf hq hu
  have hy := norm_tateUniformizationX_of_ramified_exponent q v hr₀ hr₁ hb hbN hbHalf hq hv
  have hp : StrictAnti (fun i : ℕ => r ^ i) := fun _ _ h => pow_lt_pow_right_of_lt_one₀ hr₀ hr₁ h
  have hne' : ‖tateUniformizationX q u‖ ≠ ‖-tateUniformizationX q v‖ := by
    rw [norm_neg, hx, hy]
    exact hp.injective.ne hne
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne', norm_neg, hx, hy]
  exact hp.antitone.map_min.symm

/-- The nodal formula computes the norm of the difference when the two parameters have
distinct nonsingular reductions up to inversion. -/
theorem norm_tateUniformizationX_sub_eq_one (q u v : Lˣ)
    (hq : ‖(q : L)‖ < 1) (hu : ‖(u : L)‖ = 1) (hv : ‖(v : L)‖ = 1)
    (hu₁ : ‖1 - (u : L)‖ = 1) (hv₁ : ‖1 - (v : L)‖ = 1)
    (hd : ‖(u : L) - v‖ = 1) (hp : ‖1 - (u : L) * v‖ = 1) :
    ‖tateUniformizationX q u - tateUniformizationX q v‖ = 1 := by
  let A := (u : L) / (1 - (u : L)) ^ 2
  let B := (v : L) / (1 - (v : L)) ^ 2
  have hA : 1 - (u : L) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; norm_num)
  have hB : 1 - (v : L) ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₁]; norm_num)
  have hmain : ‖A - B‖ = 1 := by
    have H : A - B = ((u : L) - v) * (1 - (u : L) * v) /
        ((1 - (u : L)) ^ 2 * (1 - (v : L)) ^ 2) := by
      dsimp [A, B]
      field_simp
      ring
    rw [H, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hd, hp, hu₁, hv₁]
    norm_num
  have hsmall : ‖tateUniformizationX q u - tateUniformizationX q v - (A - B)‖ < ‖A - B‖ := by
    rw [hmain, show tateUniformizationX q u - tateUniformizationX q v - (A - B) =
      (tateUniformizationX q u - A) - (tateUniformizationX q v - B) by ring]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans_lt
      (max_lt ((norm_tateUniformizationX_sub_le_of_norm_eq_one q u hq hu).trans_lt hq)
        ((norm_tateUniformizationX_sub_le_of_norm_eq_one q v hq hv).trans_lt hq))
  have heq := IsUltrametricDist.norm_eq_of_norm_sub_lt_left (by rwa [norm_sub_rev])
    (x := A - B) (y := tateUniformizationX q u - tateUniformizationX q v)
  exact heq.symm.trans hmain

/-- The exact denominator norm for the modular ratio at a positive cusp coordinate. -/
theorem norm_tateMarkedRatio_denominator (q u : Lˣ) {r : ℝ} {a N : ℕ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 0 < a) (haN : 2 * a < N)
    (hodd : N % 2 = 1) (hthree : N % 3 ≠ 0)
    (hq : ‖(q : L)‖ = r ^ N) (hu : ‖(u : L)‖ = r ^ a) :
    ‖tateUniformizationX q u - tateUniformizationX q (u ^ 2)‖ = r ^ min a (N - 2 * a) := by
  have hu₂ : ‖(↑(u ^ 2) : L)‖ = r ^ (2 * a) := by
    rw [Units.val_pow_eq_pow_val, norm_pow, hu, ← pow_mul, Nat.mul_comm]
  have hne : min a (N - a) ≠ min (2 * a) (N - 2 * a) := by
    rw [min_eq_left (show a ≤ N - a by omega)]
    rcases le_total (2 * a) (N - 2 * a) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  rw [norm_tateUniformizationX_sub_of_ramified_exponents q u (u ^ 2) hr₀ hr₁ ha
    (by omega) (by omega) (by omega) haN (by omega) hne hq hu hu₂,
    min_eq_left (show a ≤ N - a by omega), ← min_assoc,
    min_eq_left (show a ≤ 2 * a by omega)]

/-- The local pole bound for the modular ratio at a cusp with `0 < a < N/2`. -/
theorem norm_tateMarkedRatio_le (q u v : Lˣ) {r : ℝ} {a b N : ℕ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 0 < a) (haN : 2 * a < N) (hbN : b < N)
    (hodd : N % 2 = 1) (hthree : N % 3 ≠ 0)
    (hq : ‖(q : L)‖ = r ^ N) (hu : ‖(u : L)‖ = r ^ a) (hv : ‖(v : L)‖ = r ^ b)
    (hv₁ : b = 0 → ‖1 - (v : L)‖ = 1) :
    ‖(tateUniformizationX q u - tateUniformizationX q v) /
        (tateUniformizationX q u - tateUniformizationX q (u ^ 2))‖ ≤
      (r ^ (min a (N - 2 * a) - min b (N - b)))⁻¹ := by
  have hq₁ : ‖(q : L)‖ < 1 := by
    rw [hq]
    exact pow_lt_one₀ hr₀.le hr₁ (by omega)
  have hxu : ‖tateUniformizationX q u‖ = r ^ a := by
    rw [norm_tateUniformizationX_of_ramified_exponent q u hr₀ hr₁ ha
      (by omega) (by omega) hq hu, min_eq_left (show a ≤ N - a by omega)]
  have hxv : ‖tateUniformizationX q v‖ = r ^ min b (N - b) := by
    by_cases h : b = 0
    · simp [h] at hv ⊢
      exact norm_tateUniformizationX_eq_one q v hq₁ hv (hv₁ h)
    · exact norm_tateUniformizationX_of_ramified_exponent q v hr₀ hr₁
        (by omega) hbN (by omega) hq hv
  have hpₛ : StrictAnti (fun i : ℕ => r ^ i) :=
    fun _ _ h => pow_lt_pow_right_of_lt_one₀ hr₀ hr₁ h
  have hp := hpₛ.antitone
  have numerator := IsUltrametricDist.norm_sub_le_max (tateUniformizationX q u)
    (tateUniformizationX q v)
  rw [hxu, hxv, ← hp.map_min] at numerator
  let s := min a (N - 2 * a)
  let d := min b (N - b)
  rw [norm_div, norm_tateMarkedRatio_denominator q u hr₀ hr₁ ha haN hodd hthree hq hu]
  change ‖tateUniformizationX q u - tateUniformizationX q v‖ / r ^ s ≤ (r ^ (s - d))⁻¹
  apply (div_le_iff₀ (pow_pos hr₀ _)).mpr
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hr₀ _)]
  calc
    _ ≤ r ^ min a d * r ^ (s - d) :=
      mul_le_mul_of_nonneg_right numerator (pow_nonneg hr₀.le _)
    _ = r ^ (min a d + (s - d)) := (pow_add _ _ _).symm
    _ ≤ r ^ s := hp (by have hsa : s ≤ a := min_le_left _ _; omega)

/-- A positive first cusp coordinate and a zero second coordinate give a genuine pole. -/
theorem one_lt_norm_tateMarkedRatio_of_zero_second (q u v : Lˣ) {r : ℝ} {a N : ℕ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 0 < a) (haN : 2 * a < N)
    (hodd : N % 2 = 1) (hthree : N % 3 ≠ 0)
    (hq : ‖(q : L)‖ = r ^ N) (hu : ‖(u : L)‖ = r ^ a) (hv : ‖(v : L)‖ = 1)
    (hv₁ : ‖1 - (v : L)‖ = 1) :
    1 < ‖(tateUniformizationX q u - tateUniformizationX q v) /
        (tateUniformizationX q u - tateUniformizationX q (u ^ 2))‖ := by
  have hq₁ : ‖(q : L)‖ < 1 := by
    rw [hq]
    exact pow_lt_one₀ hr₀.le hr₁ (by omega)
  have hxu : ‖tateUniformizationX q u‖ < 1 := by
    rw [norm_tateUniformizationX_of_ramified_exponent q u hr₀ hr₁ ha
      (by omega) (by omega) hq hu, min_eq_left (show a ≤ N - a by omega)]
    exact pow_lt_one₀ hr₀.le hr₁ (by omega)
  have hxv := norm_tateUniformizationX_eq_one q v hq₁ hv hv₁
  have hnum : ‖tateUniformizationX q u - tateUniformizationX q v‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hxv]; exact hxu.ne), norm_neg, hxv, max_eq_right hxu.le]
  rw [norm_div, hnum, norm_tateMarkedRatio_denominator q u hr₀ hr₁ ha haN hodd hthree hq hu]
  exact (one_lt_div (pow_pos hr₀ _)).mpr (pow_lt_one₀ hr₀.le hr₁ (by omega))

#print axioms norm_tateUniformizationX_of_ramified_exponent
#print axioms norm_tateUniformizationX_sub_of_ramified_exponents
#print axioms norm_tateUniformizationX_sub_eq_one
#print axioms norm_tateMarkedRatio_le
#print axioms one_lt_norm_tateMarkedRatio_of_zero_second

end Tate

end IgusaTameGenus
