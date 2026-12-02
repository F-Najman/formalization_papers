import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-! # The Hasse coefficient under a strict change of parameter

Modulo degree p, a differential over a field of characteristic p is an exact
differential plus its term of degree p−1. This computes the first coefficient
of the Cartier operator under a strict coordinate change.
-/

open PowerSeries
open scoped PowerSeries
namespace IgusaHasseCoordinate
noncomputable section
variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem derivative_top (g : K⟦X⟧) :
    coeff (p - 1) (derivative g) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [coeff_derivative]
  rw [← Nat.cast_one (R := K), ← Nat.cast_add, show p - 1 + 1 = p by omega, CharP.cast_eq_zero, mul_zero]

/-- Every differential is exact through degree p−2. -/
theorem exists_truncated_primitive (f : K⟦X⟧) :
    ∃ g t : K⟦X⟧, f = derivative g + C (coeff (p-1) f) * X^(p-1) + X^p * t := by
  let g : K⟦X⟧ := mk fun i => coeff (i-1) f / (i : K)
  have h : X^p ∣ f - (derivative g + C (coeff (p-1) f) * X^(p-1)) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases he : i = p - 1
    · subst i
      simp [derivative_top, coeff_C_mul, coeff_X_pow]
    · have hlt : i + 1 < p := by omega
      have hn : (↑(i+1) : K) ≠ 0 := fun h =>
        (Nat.not_dvd_of_pos_of_lt (by omega) hlt) ((CharP.cast_eq_zero_iff K p _).mp h)
      have hd : coeff i (derivative g) = coeff i f := by
        rw [coeff_derivative]
        rw [← Nat.cast_one (R := K), ← Nat.cast_add]
        simpa only [g, coeff_mk, Nat.add_sub_cancel] using div_mul_cancel₀ (coeff i f) hn
      simp [hd, coeff_C_mul, coeff_X_pow, he]
  obtain ⟨t, ht⟩ := h
  exact ⟨g, t, by rw [← ht]; ring⟩

/-- Strict coordinate changes preserve the coefficient of degree p−1 of a differential. -/
theorem coeff_pullback (f u : K⟦X⟧) (hu : constantCoeff u = 1) :
    coeff (p-1) ((subst (X*u) f) * derivative (X*u)) = coeff (p-1) f := by
  let q : K⟦X⟧ := X*u
  have hq : HasSubst q := HasSubst.of_constantCoeff_zero' (by simp [q])
  obtain ⟨g,t,h⟩ := exists_truncated_primitive p f
  let H := substAlgHom hq (R := K)
  have hX : H X = q := substAlgHom_X hq
  have hC (a : K) : H (C a) = C a := H.commutes a
  have h' := congrArg H h
  simp only [map_add, map_mul, map_pow, hX, hC] at h'
  have hg : H (derivative g) * derivative q = derivative (subst q g) :=
    by simpa only [H, coe_substAlgHom] using (derivative_subst (f := g) hq).symm
  have hr : coeff (p-1) (q^p * H t * derivative q) = 0 := by
    apply (X_pow_dvd_iff (n := p)).mp _ _ (by have := (Fact.out : p.Prime).pos; omega)
    exact ⟨u^p * H t * derivative q, by simp only [q, mul_pow]; ring⟩
  have hq' : constantCoeff (derivative q) = 1 := by
    simp [q, Derivation.leibniz, hu, smul_eq_mul]
  have hm : coeff (p-1) (C (coeff (p-1) f) * q^(p-1) * derivative q) = coeff (p-1) f := by
    rw [show C (coeff (p-1) f) * q^(p-1) * derivative q =
        X^(p-1) * (C (coeff (p-1) f) * u^(p-1) * derivative q) by
          simp only [q, mul_pow]; ring]
    simpa [coeff_zero_eq_constantCoeff_apply, hu, hq'] using
      coeff_X_pow_mul (C (coeff (p-1) f) * u^(p-1) * derivative q) (p-1) 0
  change coeff (p-1) (subst q f * derivative q) = _
  rw [← coe_substAlgHom hq]
  rw [h', add_mul, add_mul, hg, map_add, map_add, derivative_top, hm, hr, zero_add, add_zero]

end
end IgusaHasseCoordinate
