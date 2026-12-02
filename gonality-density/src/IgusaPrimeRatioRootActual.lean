import IgusaPrimeRatioRoot
import IgusaPrimeRatioLevelNorm

/-! # The zero-exponent estimates for the actual Laurent Tate marking -/

open TauCeti IgusaTameCuspInertia
open scoped LaurentSeries

namespace IgusaPrimeRatio

noncomputable section

variable {K : Type} [Field K] {N : ℕ} [NeZero N]
variable (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)

local instance : NormedField (BaseLaurent K) := laurentNormedField K
local instance : Field (CuspLevel K N) := levelField K N
local instance : Algebra (BaseLaurent K) (CuspLevel K N) := levelAlgebra K N
local instance : Algebra K (CuspLevel K N) := levelConstantAlgebra K N
local instance : Module.Finite (BaseLaurent K) (CuspLevel K N) := levelFinite K N
local instance : Algebra.IsAlgebraic (BaseLaurent K) (CuspLevel K N) := levelAlgebraic K N
local instance : NontriviallyNormedField (BaseLaurent K) := laurentNontriviallyNormedField K
local instance : NormedField (CuspLevel K N) := levelNormedField K N
local instance : NormedAlgebra (BaseLaurent K) (CuspLevel K N) := levelNormedAlgebra K N
local instance : CompleteSpace (CuspLevel K N) := levelComplete K N
local instance : IsUltrametricDist (CuspLevel K N) := levelUltrametric K N

private theorem coe_tateVectorUnit_of_zero_exponent {v : ZMod N × ZMod N} (h : v.2 = 0) :
    (↑(tateVectorUnit ζ v) : CuspLevel K N) =
      algebraMap K (CuspLevel K N) (((ζ : Kˣ) : K) ^ v.1.val) := by
  simp only [tateVectorUnit, h, ZMod.val_zero, pow_zero, mul_one, Units.val_pow_eq_pow_val]
  change algebraMap K (CuspLevel K N) ((ζ : Kˣ) : K) ^ v.1.val = _
  rw [map_pow]

include hζ

/-- At exponent zero a nonzero first coordinate is a nontrivial constant root. Its
first three powers remain distinct from one for prime levels at least seven. -/
theorem norm_one_sub_tateVectorUnit_pow_of_zero_exponent {v : ZMod N × ZMod N}
    (hprime : N.Prime) (hv₀ : v.2 = 0) (hv₁ : v.1 ≠ 0)
    {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    ‖1 - (↑(tateVectorUnit ζ v) : CuspLevel K N) ^ k‖ = 1 := by
  rw [coe_tateVectorUnit_of_zero_exponent ζ hv₀, ← map_pow, ← map_one (algebraMap K (CuspLevel K N)),
    ← map_sub]
  apply norm_level_const_eq_one (N := N)
  intro h
  have H := (hζ.pow_eq_one_iff_dvd (v.1.val * k)).mp (by
    rw [pow_mul]
    exact (sub_eq_zero.mp h).symm)
  rcases hprime.dvd_mul.mp H with h | h
  · exact (not_le_of_gt (ZMod.val_lt v.1)) (Nat.le_of_dvd (ZMod.val_pos.mpr hv₁) h)
  · exact (not_le_of_gt hkN) (Nat.le_of_dvd hk h)

/-- At exponent zero a nonzero vector gives a constant root at distance one from one. -/
theorem norm_one_sub_tateVectorUnit_of_second_zero (hprime : N.Prime)
    {v : ZMod N × ZMod N} (h0 : v.2 = 0) (hv : v ≠ 0) :
    ‖1 - (tateVectorUnit ζ v : CuspLevel K N)‖ = 1 := by
  have h1 : v.1 ≠ 0 := by
    intro h
    apply hv
    exact Prod.ext h h0
  simpa only [pow_one] using
    norm_one_sub_tateVectorUnit_pow_of_zero_exponent ζ hζ hprime h0 h1
      (k := 1) (by decide) hprime.one_lt

/-- At an actual Tate marking with zero first cusp exponent, the modular ratio has norm one. -/
theorem norm_tateVectorRatio_of_zero_first (hprime : N.Prime) (hN : 7 ≤ N)
    (u v : ZMod N × ZMod N) (hu₀ : u.2 = 0) (hu₁ : u.1 ≠ 0) (hv₂ : v.2 ≠ 0) :
    let q := tatePeriod K N
    let x := tateVectorUnit ζ u
    let y := tateVectorUnit ζ v
    ‖tateUniformizationX q x - tateUniformizationX q (x ^ 2)‖ = 1 ∧
    ‖(tateUniformizationX q x - tateUniformizationX q y) /
      (tateUniformizationX q x - tateUniformizationX q (x ^ 2))‖ = 1 := by
  dsimp only
  have hr₀ := tateRadius_pos K N
  have hr₁ := tateRadius_lt_one K N
  have hv₀ : 0 < v.2.val := ZMod.val_pos.mpr hv₂
  apply norm_tateRatio_of_root_first (tatePeriod K N) (tateVectorUnit ζ u) (tateVectorUnit ζ v)
  · rw [norm_tateVectorUnit, hu₀, ZMod.val_zero, pow_zero]
  · simpa only [pow_one] using
      norm_one_sub_tateVectorUnit_pow_of_zero_exponent ζ hζ hprime hu₀ hu₁
        (k := 1) (by decide) (by omega)
  · exact norm_one_sub_tateVectorUnit_pow_of_zero_exponent ζ hζ hprime hu₀ hu₁
      (k := 2) (by decide) (by omega)
  · exact norm_one_sub_tateVectorUnit_pow_of_zero_exponent ζ hζ hprime hu₀ hu₁
      (k := 3) (by decide) (by omega)
  · rw [norm_tatePeriod, norm_tateVectorUnit]
    exact pow_lt_pow_right_of_lt_one₀ hr₀ hr₁ (ZMod.val_lt v.2)
  · rw [norm_tateVectorUnit]
    exact pow_lt_one₀ hr₀.le hr₁ hv₀.ne'

/-- At an actual Tate marking with positive first cusp exponent and zero second exponent,
the numerator has norm one and the genuine pole has the indicated exact norm. -/
theorem norm_tateVectorRatio_of_zero_second (hprime : N.Prime) (hN : 7 ≤ N)
    (u v : ZMod N × ZMod N) (hu₂ : u.2 ≠ 0) (huN : 2 * u.2.val < N)
    (hv₀ : v.2 = 0) (hv₁ : v.1 ≠ 0) :
    let q := tatePeriod K N
    let x := tateVectorUnit ζ u
    let y := tateVectorUnit ζ v
    ‖tateUniformizationX q x - tateUniformizationX q y‖ = 1 ∧
    ‖(tateUniformizationX q x - tateUniformizationX q y) /
      (tateUniformizationX q x - tateUniformizationX q (x ^ 2))‖ =
      (tateRadius K N ^ min u.2.val (N - 2 * u.2.val))⁻¹ ∧
    1 < ‖(tateUniformizationX q x - tateUniformizationX q y) /
      (tateUniformizationX q x - tateUniformizationX q (x ^ 2))‖ := by
  dsimp only
  have hodd : N % 2 = 1 := by
    obtain ⟨m, hm⟩ := hprime.odd_of_ne_two (by omega)
    omega
  have hthree : N % 3 ≠ 0 := by
    intro h
    have H := (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h : 3 ∣ N)
    omega
  apply norm_tateRatio_of_root_second (tatePeriod K N) (tateVectorUnit ζ u) (tateVectorUnit ζ v)
    (r := tateRadius K N)
    (a := u.2.val) (N := N) (tateRadius_pos K N) (tateRadius_lt_one K N)
    (ZMod.val_pos.mpr hu₂) huN hodd hthree
  · exact norm_tatePeriod K N
  · exact norm_tateVectorUnit ζ u
  · rw [norm_tateVectorUnit, hv₀, ZMod.val_zero, pow_zero]
  · simpa only [pow_one] using
      norm_one_sub_tateVectorUnit_pow_of_zero_exponent ζ hζ hprime hv₀ hv₁
        (k := 1) (by decide) (by omega)

#print axioms norm_one_sub_tateVectorUnit_pow_of_zero_exponent
#print axioms norm_one_sub_tateVectorUnit_of_second_zero
#print axioms norm_tateVectorRatio_of_zero_first
#print axioms norm_tateVectorRatio_of_zero_second

end

end IgusaPrimeRatio
