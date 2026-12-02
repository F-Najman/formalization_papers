module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Clearing denominators in the reduced rational power series in Streng's Proposition 4.7. -/

public noncomputable section
namespace X1191.StrengIntegrality

open PowerSeries

/-- Coefficientwise inclusion of integral formal series in rational formal series. -/
abbrev intSeriesMap := PowerSeries.map (Int.castRingHom ℚ)

private theorem intSeriesMap_injective : Function.Injective intSeriesMap :=
  PowerSeries.map_injective _ Int.cast_injective

/-- If a bounded-denominator rational series has a positive integral power in ℤ[[X]],
then all its coefficients are integers. Reducing the power identity modulo a prime
dividing the denominator allows that prime to be canceled from every coefficient. -/
theorem integral_of_bounded_of_pow {f : PowerSeries ℚ} {n : ℕ} (hn : 0 < n)
    (b : PowerSeries ℤ) (hb : f^n = intSeriesMap b)
    (D : ℕ) (hD : 0 < D) (a : PowerSeries ℤ)
    (ha : intSeriesMap a = (D : PowerSeries ℚ) * f) :
    ∃ c : PowerSeries ℤ, intSeriesMap c = f := by
  induction D using Nat.strong_induction_on generalizing a with
  | ind D ih =>
    by_cases h1 : D = 1
    · exact ⟨a, by simpa [h1] using ha⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    let : Fact p.Prime := ⟨hp⟩
    have hpow : a^n = ((D : PowerSeries ℤ)^n) * b := by
      apply intSeriesMap_injective
      simp only [map_pow, map_mul, map_natCast, ha, mul_pow, hb]
    let red := PowerSeries.map (Int.castRingHom (ZMod p))
    have hd0 : (D : PowerSeries (ZMod p)) = 0 := by
      have hh : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D p).mpr hpd
      have hh' := congrArg (C (R := ZMod p)) hh
      simpa using hh'
    have ha0 : red a = 0 := by
      have hh := congrArg red hpow
      simp only [map_pow, map_mul, map_natCast, hd0, zero_pow hn.ne', zero_mul] at hh
      exact pow_eq_zero_iff hn.ne' |>.mp hh
    have hc (j : ℕ) : (p : ℤ) ∣ coeff j a := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hh := congrArg (coeff j) ha0
      simpa [red] using hh
    let c := PowerSeries.mk fun j ↦ coeff j a / (p:ℤ)
    have hc' : a = (p : PowerSeries ℤ) * c := by
      ext j
      simp [c, Int.mul_ediv_cancel' (hc j)]
    have he : 0 < D / p := Nat.div_pos (Nat.le_of_dvd hD hpd) hp.pos
    apply ih (D / p) (Nat.div_lt_self hD hp.one_lt) he c
    have hpQ : (p : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have hh := congrArg (constantCoeff (R := ℚ)) hz
      simp [hp.ne_zero] at hh
    apply mul_left_cancel₀ hpQ
    rw [← map_natCast intSeriesMap p, ← map_mul, ← hc', ha, map_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.mul_div_cancel' hpd]

end X1191.StrengIntegrality
