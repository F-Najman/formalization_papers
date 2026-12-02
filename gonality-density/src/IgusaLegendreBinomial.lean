import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The Legendre binomial coefficient

The coefficient of degree 2m in the m-th power of the Legendre product
in the even parameter is a signed sum of squared binomial coefficients.
-/

open scoped BigOperators PowerSeries

namespace IgusaLegendreBinomial

open PowerSeries

private theorem coeff_one_add_C_mul_X_pow {K : Type*} [CommRing K] (a : K) {m i : ℕ}
    (hi : i ≤ m) :
    coeff i ((1 + C a * X : K⟦X⟧) ^ m) = (m.choose i : K) * a ^ i := by
  rw [add_comm, add_pow, map_sum]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, coeff_mul_natCast, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj.symm]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim

/-- The central even coefficient of the Legendre product is the signed Deuring
polynomial sum. The identity holds over any commutative ring. -/
theorem coeff_two_mul_pow {K : Type*} [CommRing K] (lam : K) (m : ℕ) :
    coeff (2 * m) (((1 - X ^ 2) * (1 - C lam * X ^ 2) : K⟦X⟧) ^ m) =
      (-1 : K) ^ m * ∑ i ∈ Finset.range (m + 1), (m.choose i : K) ^ 2 * lam ^ i := by
  let e := PowerSeries.expand (R := K) 2 (by decide)
  have he : e (((1 - C lam * X) * (1 - X)) ^ m) =
      (((1 - X ^ 2) * (1 - C lam * X ^ 2) : K⟦X⟧) ^ m) := by
    simp [e, PowerSeries.expand_C, mul_comm]
  rw [← he]
  change coeff (2 * m) (PowerSeries.expand 2 (by decide)
    (((1 - C lam * X) * (1 - X)) ^ m)) = _
  rw [coeff_expand_mul, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m := Finset.mem_range_succ_iff.mp hi
  have hleft : (1 - C lam * X : K⟦X⟧) = 1 + C (-lam) * X := by simp [sub_eq_add_neg]
  have hright : (1 - X : K⟦X⟧) = 1 + C (-1 : K) * X := by simp [sub_eq_add_neg]
  dsimp only
  rw [hleft, hright, coeff_one_add_C_mul_X_pow _ hi',
    coeff_one_add_C_mul_X_pow _ (Nat.sub_le m i), Nat.choose_symm hi']
  have hsign : (-lam) ^ i = (-1 : K) ^ i * lam ^ i := by rw [← mul_pow, neg_one_mul]
  calc
    _ = ((-1 : K) ^ i * (-1) ^ (m - i)) * ((m.choose i : K) ^ 2 * lam ^ i) := by
      rw [hsign]
      ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

/-- If the invariant differential is normalized by an inverse square root,
its coefficient just below the characteristic is read off from the finite power. -/
theorem coeff_pred_eq_coeff_pow_of_sq_mul_eq_one {K : Type*} [CommRing K]
    {p m : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * m + 1)
    (B u : K⟦X⟧) (heq : u ^ 2 * B = 1) (hu : constantCoeff u = 1) :
    coeff (p - 1) u = coeff (p - 1) (B ^ m) := by
  have hid : u = B ^ m * u ^ p := calc
    u = (u ^ 2 * B) ^ m * u := by rw [heq, one_pow, one_mul]
    _ = B ^ m * (u ^ (2 * m) * u) := by rw [mul_pow, ← pow_mul]; ac_rfl
    _ = _ := by rw [hp, pow_succ]
  obtain ⟨v, hv⟩ : (X : K⟦X⟧) ∣ u - 1 :=
    X_dvd_iff.mpr (by rw [map_sub, map_one, hu, sub_self])
  have huv : u = 1 + X * v := by rw [← hv, add_comm, sub_add_cancel]
  let _ : CharP K⟦X⟧ p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hpow : u ^ p = 1 + X ^ p * v ^ p := by
    rw [huv, add_pow_char, one_pow, mul_pow]
  calc
    coeff (p - 1) u = coeff (p - 1) (B ^ m * u ^ p) := congrArg _ hid
    _ = coeff (p - 1) (B ^ m) := by
      rw [hpow, mul_add, mul_one, map_add,
        show B ^ m * (X ^ p * v ^ p) = (B ^ m * v ^ p) * X ^ p by ac_rfl,
        coeff_mul_X_pow', ite_eq_right (by omega), add_zero]

end IgusaLegendreBinomial
