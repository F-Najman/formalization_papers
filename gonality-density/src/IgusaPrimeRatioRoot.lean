import IgusaTameGenusTateNorm

/-! # The root-of-unity cusp cases for the marked Tate ratio -/

open TauCeti IgusaTameGenus

namespace IgusaPrimeRatio

section Tate

variable {L : Type*} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]

private theorem norm_tateX_lt_one_of_strict_annulus (q v : Lˣ)
    (hqv : ‖(q : L)‖ < ‖(v : L)‖) (hv : ‖(v : L)‖ < 1) :
    ‖tateUniformizationX q v‖ < 1 := by
  apply (norm_tateUniformizationX_le_max q v hqv hv).trans_lt
  exact max_lt hv ((div_lt_one (norm_pos_iff.mpr v.ne_zero)).mpr hqv)

/-- The difference between the x-coordinates of a unit with nonsingular reduction
and a point of the strict Tate annulus has norm one. -/
theorem norm_tateX_sub_strict_annulus_eq_one (q u v : Lˣ)
    (hu : ‖(u : L)‖ = 1) (hu₁ : ‖1 - (u : L)‖ = 1)
    (hqv : ‖(q : L)‖ < ‖(v : L)‖) (hv : ‖(v : L)‖ < 1) :
    ‖tateUniformizationX q u - tateUniformizationX q v‖ = 1 := by
  have hx := norm_tateUniformizationX_eq_one q u (hqv.trans hv) hu hu₁
  have hy := norm_tateX_lt_one_of_strict_annulus q v hqv hv
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by rw [norm_neg, hx]; exact hy.ne'), norm_neg, hx, max_eq_left hy.le]

/-- At first cusp exponent zero, the root parameter and its square have distinct
reductions up to inversion. The denominator and the marked ratio then have norm one. -/
theorem norm_tateRatio_of_root_first (q u v : Lˣ)
    (hu : ‖(u : L)‖ = 1) (hu₁ : ‖1 - (u : L)‖ = 1)
    (hu₂ : ‖1 - (u : L) ^ 2‖ = 1) (hu₃ : ‖1 - (u : L) ^ 3‖ = 1)
    (hqv : ‖(q : L)‖ < ‖(v : L)‖) (hv : ‖(v : L)‖ < 1) :
    ‖tateUniformizationX q u - tateUniformizationX q (u ^ 2)‖ = 1 ∧
    ‖(tateUniformizationX q u - tateUniformizationX q v) /
      (tateUniformizationX q u - tateUniformizationX q (u ^ 2))‖ = 1 := by
  have hden := norm_tateUniformizationX_sub_eq_one q u (u ^ 2) (hqv.trans hv) hu
    (by rw [Units.val_pow_eq_pow_val, norm_pow, hu, one_pow]) hu₁
    (by simpa only [Units.val_pow_eq_pow_val] using hu₂)
    (by
      rw [Units.val_pow_eq_pow_val,
        show (u : L) - (u : L) ^ 2 = (u : L) * (1 - (u : L)) by ring,
        norm_mul, hu, hu₁, mul_one])
    (by
      rw [Units.val_pow_eq_pow_val, show (u : L) * (u : L) ^ 2 = (u : L) ^ 3 by ring]
      exact hu₃)
  refine ⟨hden, ?_⟩
  rw [norm_div, norm_tateX_sub_strict_annulus_eq_one q u v hu hu₁ hqv hv, hden, div_one]

/-- With positive first exponent and a nontrivial root in the second coordinate, the
numerator has norm one and the marked ratio has a genuine pole. -/
theorem norm_tateRatio_of_root_second (q u v : Lˣ) {r : ℝ} {a N : ℕ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 0 < a) (haN : 2 * a < N)
    (hodd : N % 2 = 1) (hthree : N % 3 ≠ 0)
    (hq : ‖(q : L)‖ = r ^ N) (hu : ‖(u : L)‖ = r ^ a)
    (hv : ‖(v : L)‖ = 1) (hv₁ : ‖1 - (v : L)‖ = 1) :
    ‖tateUniformizationX q u - tateUniformizationX q v‖ = 1 ∧
    ‖(tateUniformizationX q u - tateUniformizationX q v) /
      (tateUniformizationX q u - tateUniformizationX q (u ^ 2))‖ =
      (r ^ min a (N - 2 * a))⁻¹ ∧
    1 < ‖(tateUniformizationX q u - tateUniformizationX q v) /
      (tateUniformizationX q u - tateUniformizationX q (u ^ 2))‖ := by
  have hqu : ‖(q : L)‖ < ‖(u : L)‖ := by
    rw [hq, hu]
    exact pow_lt_pow_right_of_lt_one₀ hr₀ hr₁ (by omega)
  have hu' : ‖(u : L)‖ < 1 := by
    rw [hu]
    exact pow_lt_one₀ hr₀.le hr₁ ha.ne'
  have hnum : ‖tateUniformizationX q u - tateUniformizationX q v‖ = 1 := by
    rw [norm_sub_rev]
    exact norm_tateX_sub_strict_annulus_eq_one q v u hv hv₁ hqu hu'
  refine ⟨hnum, ?_, one_lt_norm_tateMarkedRatio_of_zero_second q u v
    hr₀ hr₁ ha haN hodd hthree hq hu hv hv₁⟩
  rw [norm_div, hnum, norm_tateMarkedRatio_denominator q u hr₀ hr₁ ha haN hodd hthree hq hu,
    one_div]

#print axioms norm_tateRatio_of_root_first
#print axioms norm_tateRatio_of_root_second

end Tate

end IgusaPrimeRatio
