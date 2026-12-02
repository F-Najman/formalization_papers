import Theorem13a

/-! # The lift degree and the best Theorem 1.3(a) bound at level 1110 -/

open AlgebraicGeometry CategoryTheory CongruenceSubgroup TheoremTwelve
open ArithmeticFunction SporadicLifts

namespace SectionFive

theorem primitiveCount_1110 : primitiveCount 1110 = 787968 := by
  have h := primitiveCount_eq_jordanTotient (n := 1110) (by decide)
  rw [show (1110 : ℕ) = 37 * (2 * (3 * 5)) by decide,
    (isMultiplicative_jordanTotient 2).map_mul_of_coprime (by decide : Nat.Coprime 37 (2 * (3 * 5))),
    (isMultiplicative_jordanTotient 2).map_mul_of_coprime (by decide : Nat.Coprime 2 (3 * 5)),
    (isMultiplicative_jordanTotient 2).map_mul_of_coprime (by decide : Nat.Coprime 3 5),
    jordanTotient_apply_prime 2 (by decide : Nat.Prime 37),
    jordanTotient_apply_prime 2 Nat.prime_two, jordanTotient_apply_prime 2 Nat.prime_three,
    jordanTotient_apply_prime 2 (by decide : Nat.Prime 5)] at h
  norm_num at h
  exact_mod_cast h

private theorem index_eq_half_primitiveCount {n : ℕ} (hn : 4 ≤ n) :
    (Theorem12.modularIndex (Gamma1 n) : ℚ) = (primitiveCount n : ℚ) / 2 := by
  rw [← gammaOneJordanIndex_eq_modularIndex n hn, gammaOneJordanIndex,
    ← primitiveCount_eq_jordanTotient (by omega : 0 < n), Int.cast_natCast]

theorem remark52_index_37 : Theorem12.modularIndex (Gamma1 37) = 684 := by
  have h := index_eq_half_primitiveCount (n := 37) (by decide)
  rw [primitiveCount_37] at h
  norm_num at h
  exact_mod_cast h

theorem remark52_index_1110 : Theorem12.modularIndex (Gamma1 1110) = 393984 := by
  have h := index_eq_half_primitiveCount (n := 1110) (by decide)
  rw [primitiveCount_1110] at h
  norm_num at h
  exact_mod_cast h

/-- The projective index ratio D₁₁₁₀/D₃₇ is 576. -/
theorem remark52_index_ratio :
    Theorem12.modularIndex (Gamma1 1110) = 576 * Theorem12.modularIndex (Gamma1 37) := by
  rw [remark52_index_1110, remark52_index_37]

/-- The forgetful morphism X₁(1110) → X₁(37) has degree 576. -/
theorem remark52_forgetLevel_degree :
    Module.finrank (forgetLevel 37 30 (by decide) (by decide)).functionFieldMap.hom.fieldRange
      (curve 1110 (by decide)).functionField = 576 := by
  have h := forgetLevel_degree_mul_primitiveCount (a := 37) (d := 30) (by decide) (by decide)
  change _ * primitiveCount 37 = primitiveCount 1110 at h
  rw [primitiveCount_37, primitiveCount_1110, show 787968 = 576 * 1368 by norm_num] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1368) h

private theorem level37_valid : 4 ≤ 37 := by decide

private theorem scale30_pos : 0 < 30 := by decide

/-- Each lift of a closed degree-six point of X₁(37) is closed and has degree at most 3456. -/
theorem remark52_lift_closed_degree_le (x : curve 37 level37_valid)
    (hx : IsClosed ({x} : Set _)) (hdeg : (curve 37 level37_valid ↘ Spec (.of ℚ)).residueDegree x = 6)
    (y : curve 1110 (by decide)) (hy : forgetLevel 37 30 level37_valid scale30_pos y = x) :
    IsClosed ({y} : Set _) ∧ (curve 1110 (by decide) ↘ Spec (.of ℚ)).residueDegree y ≤ 3456 := by
  refine ⟨closed_of_forgetLevel_closed level37_valid scale30_pos y (hy ▸ hx), ?_⟩
  let f := forgetLevel 37 30 level37_valid scale30_pos
  let g := curve 37 level37_valid ↘ Spec (.of ℚ)
  change g.residueDegree x = 6 at hdeg
  have h := lift_degree_le g f y
  rw [show f ≫ g = _ from forgetLevel_over level37_valid scale30_pos,
    show Module.finrank f.functionFieldMap.hom.fieldRange (curve 1110 (by decide)).functionField
      = 576 from remark52_forgetLevel_degree, show f y = x from hy, hdeg] at h
  exact h

theorem remark52_prime_ge_seven {p : ℕ} (hp : p.Prime) (hg : ¬ p ∣ 1110) : 7 ≤ p := by
  by_contra! h
  interval_cases p <;> first | exact hg (by decide) | exact (by decide : ¬ Nat.Prime _) hp

/-- For primes available at level 1110, the factor multiplying the index is at most 1/128. -/
theorem remark52_coefficient_le {p : ℕ} (hp : 7 ≤ p) :
    ((p : ℚ) - 1) / (12 * ((p : ℚ) + 1)^2) ≤ 1 / 128 := by
  have hpQ : (7 : ℚ) ≤ p := by exact_mod_cast hp
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hpQ) (show (0 : ℚ) ≤ 3 * (p : ℚ) - 5 by linarith)
  nlinarith only [h]

/-- Theorem 1.3(a) at 7 gives finiteness in every degree below 3078 on X₁(1110). -/
theorem remark52_density_bound :
    DensityBound (curve 1110 (by decide) ↘ Spec (.of ℚ)) 3078 1 := by
  let : NeZero 1110 := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := Theorem13.densityBound_all_primes 1110 7 (by decide) (by decide)
  rw [primitiveCount_1110] at h
  intro d hd
  apply h
  norm_num at hd ⊢
  omega

/-- The bound 3078 is attained by choosing 7 in the formula of Theorem 1.3(a). -/
theorem remark52_threshold_at_seven :
    ((7 : ℚ) - 1) / (12 * ((7 : ℚ) + 1)^2) * Theorem12.modularIndex (Gamma1 1110) = 3078 := by
  rw [remark52_index_1110]
  norm_num

/-- No prime of good reduction gives a larger lower bound from Theorem 1.3(a) at level 1110. -/
theorem remark52_threshold_le {p : ℕ} (hp : p.Prime) (hg : ¬ p ∣ 1110) :
    ((p : ℚ) - 1) / (12 * ((p : ℚ) + 1)^2) * Theorem12.modularIndex (Gamma1 1110) ≤ 3078 := by
  rw [← remark52_threshold_at_seven]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hc := remark52_coefficient_le (remark52_prime_ge_seven hp hg)
  simpa only [show ((7 : ℚ) - 1) / (12 * ((7 : ℚ) + 1)^2) = 1 / 128 by norm_num] using hc

#print axioms remark52_index_ratio
#print axioms remark52_forgetLevel_degree
#print axioms remark52_lift_closed_degree_le
#print axioms remark52_density_bound
#print axioms remark52_threshold_at_seven
#print axioms remark52_threshold_le

/-- At every positive multiple of 1110, the best possible threshold from Theorem
1.3(a) lies strictly below the degree estimate for a lift of a sextic point of X₁(37). -/
theorem remark52_multiples {N ℓ : ℕ} (hN : 0 < N) (hm : 1110 ∣ N)
    (hp : ℓ.Prime) (hg : ¬ ℓ ∣ N) :
    ((ℓ : ℚ) - 1) / (12 * ((ℓ : ℚ) + 1)^2) * Theorem12.modularIndex (Gamma1 N) <
      6 * (Theorem12.modularIndex (Gamma1 N) : ℚ) / Theorem12.modularIndex (Gamma1 37) := by
  have hh := Nat.le_of_dvd hN hm
  have hi : (0 : ℚ) < Theorem12.modularIndex (Gamma1 N) := by
    rw [index_eq_half_primitiveCount (by omega : 4 ≤ N)]
    exact div_pos (by exact_mod_cast primitiveCount_pos hN) (by norm_num)
  have hc := remark52_coefficient_le (remark52_prime_ge_seven hp (fun h ↦ hg (h.trans hm)))
  rw [remark52_index_37]
  calc
    _ ≤ 1 / 128 * (Theorem12.modularIndex (Gamma1 N) : ℚ) := mul_le_mul_of_nonneg_right hc hi.le
    _ < _ := by push_cast; linarith

#print axioms remark52_multiples

end SectionFive
