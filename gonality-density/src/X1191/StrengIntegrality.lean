module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic

/-! The coefficient argument in Streng, Proposition 4.7, for reduced Siegel products
at odd level. -/

public noncomputable section
namespace X1191.StrengIntegrality
open PowerSeries

local notation "S" => PowerSeries ℤ

/-- The formal units congruent to 1 modulo the indicated power of the local parameter. -/
def filtration (d : ℕ) : Subgroup Sˣ where
  carrier := {u | (X : S)^d ∣ (u : S) - 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (X : S)^d ∣ (a : S) - 1 at ha
    change (X : S)^d ∣ (b : S) - 1 at hb
    change (X : S)^d ∣ (a : S) * b - 1
    rw [show (a : S) * b - 1 = ((a : S) - 1) * b + ((b : S) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) hb
  inv_mem' := by
    intro a ha
    change (X : S)^d ∣ (a : S) - 1 at ha
    change (X : S)^d ∣ (↑a⁻¹ : S) - 1
    rw [show (↑a⁻¹ : S) - 1 = -(((a : S) - 1) * ↑a⁻¹) by rw [sub_mul]; simp]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left ha _)

private theorem filtration_anti {i j : ℕ} (h : i ≤ j) : filtration j ≤ filtration i :=
  fun _ hu ↦ (pow_dvd_pow X h).trans hu

/-- Coefficient of the first possible nonconstant term. -/
def firstCoeff (d : ℕ) (u : Sˣ) : ℤ := coeff d ((u : S) - 1)

private theorem filtration_succ_iff {d : ℕ} {u : Sˣ} (hu : u ∈ filtration d) :
    u ∈ filtration (d+1) ↔ firstCoeff d u = 0 := by
  change X^(d+1) ∣ ((u : S) - 1) ↔ _
  rw [X_pow_dvd_iff]
  constructor
  · exact fun h ↦ h _ (by omega)
  · intro h j hj
    rcases Nat.lt_or_eq_of_le (show j ≤ d by omega) with hlt | rfl
    · exact X_pow_dvd_iff.mp hu j hlt
    · exact h

private theorem firstCoeff_mul {d : ℕ} (hd : 0 < d) {u v : Sˣ}
    (hu : u ∈ filtration d) (hv : v ∈ filtration d) :
    firstCoeff d (u*v) = firstCoeff d u + firstCoeff d v := by
  have hdvd : (X : S)^(d+d) ∣ ((u:S)-1)*((v:S)-1) := by
    rw [pow_add]
    exact mul_dvd_mul hu hv
  have hz := X_pow_dvd_iff.mp hdvd d (by omega)
  unfold firstCoeff
  rw [Units.val_mul, show (u:S)*v-1 = ((u:S)-1) + ((v:S)-1) + ((u:S)-1)*((v:S)-1) by ring]
  simp only [map_add, hz, add_zero]

private def coefficientHom (d : ℕ) (hd : 0 < d) : filtration d →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (firstCoeff d u.val)
  map_one' := by simp [firstCoeff]
  map_mul' u v := firstCoeff_mul hd u.property v.property

private theorem firstCoeff_pow {d : ℕ} (hd : 0 < d) (u : Sˣ) (hu : u ∈ filtration d) (n : ℕ) :
    firstCoeff d (u^n) = (n : ℤ) * firstCoeff d u := by
  exact congrArg Multiplicative.toAdd ((coefficientHom d hd).map_pow (⟨u,hu⟩ : filtration d) n)
    |>.trans (by simp; exact Or.inl rfl)

private theorem firstCoeff_zpow {d : ℕ} (hd : 0 < d) (u : Sˣ) (hu : u ∈ filtration d) (n : ℤ) :
    firstCoeff d (u^n) = n * firstCoeff d u := by
  exact congrArg Multiplicative.toAdd ((coefficientHom d hd).map_zpow (⟨u,hu⟩ : filtration d) n)
    |>.trans (by simp; exact Or.inl rfl)

private theorem filtration_of_pow {n : ℕ} (hn : 0 < n) {u : Sˣ} (hu : u ∈ filtration 1)
    (d : ℕ) (hp : u^n ∈ filtration d) : u ∈ filtration d := by
  induction d with
  | zero => exact filtration_anti (Nat.zero_le 1) hu
  | succ d ih =>
    by_cases hd : d = 0
    · simpa [hd] using hu
    have hpos : 0 < d := Nat.pos_of_ne_zero hd
    have hu' := ih (filtration_anti (Nat.le_succ d) hp)
    apply (filtration_succ_iff hu').mpr
    have hc := (filtration_succ_iff ((filtration d).pow_mem hu' n)).mp hp
    rw [firstCoeff_pow hpos u hu' n] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hn.ne')

/-- A power of a normalized integral unit can agree to finite precision with a triangular
Euler product only when every exponent is divisible by that power. The error may be any
unit congruent to 1 beyond the largest degree being inspected. -/
theorem exponent_dvd {n : ℕ} (hn : 0 < n) {m d : ℕ} (hd : 0 < d)
    (u : Sˣ) (hu : u ∈ filtration 1) (E : Fin m → Sˣ) (a : Fin m → ℤ)
    (hE : ∀ i, E i ∈ filtration (d+i.val))
    (hcoeff : ∀ i, firstCoeff (d+i.val) (E i) = -1)
    (r : Sˣ) (hr : r ∈ filtration (d+m)) (h : u^n = (∏ i, E i ^ a i) * r) :
    ∀ i, (n : ℤ) ∣ a i := by
  induction m generalizing d u with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ m ih =>
    let t := (∏ i : Fin m, E i.succ ^ a i.succ) * r
    have ht : t ∈ filtration (d+1) := by
      apply (filtration _).mul_mem _ (filtration_anti (by omega : d+1 ≤ d+(m+1)) hr)
      exact (filtration _).prod_mem fun i _ ↦ (filtration _).zpow_mem
        (filtration_anti (by simp : d+1 ≤ d+i.succ.val) (hE i.succ)) _
    have h0 : E 0 ∈ filtration d := by simpa using hE 0
    have c0 : firstCoeff d (E 0) = -1 := by simpa using hcoeff 0
    have hprod : u^n = E 0 ^ a 0 * t := by simpa only [t, Fin.prod_univ_succ, mul_assoc] using h
    have ht' := filtration_anti (Nat.le_succ d) ht
    have hu' := filtration_of_pow hn hu d (hprod ▸
      (filtration d).mul_mem ((filtration d).zpow_mem h0 _) ht')
    have hfirst := congrArg (firstCoeff d) hprod
    rw [firstCoeff_pow hd _ hu', firstCoeff_mul hd ((filtration d).zpow_mem h0 _) ht',
      firstCoeff_zpow hd _ h0, c0, (filtration_succ_iff ht').mp ht] at hfirst
    have hav : a 0 = (n:ℤ) * (-firstCoeff d u) := by linarith
    refine Fin.cases ⟨_, hav⟩ (fun j ↦ ?_)
    let u' := u / E 0 ^ (-firstCoeff d u)
    have hu1 : u' ∈ filtration 1 := (filtration 1).div_mem hu ((filtration 1).zpow_mem
      (filtration_anti hd h0) _)
    have hu'n : u'^n = t := by
      rw [show u'^n = u^n / (E 0 ^ (-firstCoeff d u))^n by exact div_pow _ _ _, hprod]
      rw [← zpow_natCast (E 0 ^ (-firstCoeff d u)) n, ← zpow_mul, mul_comm (-firstCoeff d u), ← hav]
      exact mul_div_cancel_left _ _
    apply ih (d := d+1) (by omega) u' hu1 (fun i ↦ E i.succ) (fun i ↦ a i.succ)
      (fun i ↦ by simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val] using hE i.succ)
      (fun i ↦ by simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val] using hcoeff i.succ)
      (by simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hr) hu'n j

private theorem eulerUnit_isUnit (k : ℕ) :
    IsUnit (1 - (X : S)^(k+1)) := isUnit_iff_constantCoeff.mpr (by simp)

/-- The first Euler factor of the reduced Siegel function with label k+1. -/
def eulerUnit (k : ℕ) : Sˣ := (eulerUnit_isUnit k).unit

@[simp] theorem coe_eulerUnit (k : ℕ) : (eulerUnit k : S) = 1 - X^(k+1) :=
  (eulerUnit_isUnit k).unit_spec

/-- At 191, a reduced Siegel product modulo X⁹⁶ has the same first 95 coefficients
as the product of the 95 factors 1−Xᵏ with their respective exponents. If it is
an nth power of a normalized integral series then all 95 exponents are multiples of n. -/
theorem exponent_dvd_191 {n : ℕ} (hn : 0 < n) (u : Sˣ) (hu : u ∈ filtration 1)
    (a : Fin 95 → ℤ) (r : Sˣ) (hr : r ∈ filtration 96)
    (h : u^n = (∏ i, eulerUnit i.val ^ a i) * r) : ∀ i, (n : ℤ) ∣ a i := by
  apply exponent_dvd hn (d := 1) (by decide) u hu (fun i ↦ eulerUnit i.val) a _ _ r hr h
  · intro i
    change X ^ (1 + i.val) ∣ ((eulerUnit i.val : S) - 1)
    simp [Nat.add_comm]
  · intro i
    simp [firstCoeff, Nat.add_comm, coeff_X_pow]

end X1191.StrengIntegrality
