import IgusaPrimeRatioTate
import IgusaPrimeRatioRootActual

/-! # The translated Tate norm bound at a positive first coordinate -/

open AlgebraicGeometry CategoryTheory
open TauCeti
open IgusaTameCuspInertia IgusaTameGenus IgusaMarkedTower IgusaGonality

namespace IgusaPrimeRatio

noncomputable section

variable {K : Type} [Field K] {N p : ℕ} [NeZero N]
variable (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)
variable (T : Mark K p N)

local instance : Field (CuspLevel K N) := levelField K N
local instance : Algebra K (CuspLevel K N) := levelConstantAlgebra K N
local instance : NormedField (CuspLevel K N) := levelNormedField K N

/-- At each positive representative of a prime-level cusp, the norm of the
actual translated ratio is bounded by the inverse radius to the pole budget. -/
theorem norm_ratio_tate_le_of_prime_positive_first (hlevel : 4 ≤ N) (hprime : N.Prime)
    (hs : T.Stable) (g : LevelGroup p 0 N)
    (φ : T.base.functionField →ₐ[K] CuspLevel K N)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericPointMap T =
      IgusaTameCusp.classifying ζ hζ T.tame)
    (ha : 0 < (firstColumn g).2.val) (haN : 2 * (firstColumn g).2.val < N) :
    ‖φ (T.tameFieldAction hs g (ratio T))‖ ≤
      ((tateRadius K N) ^ (cuspPoleBound N (firstColumn g).2.val (secondColumn g).2.val))⁻¹ := by
  have hodd : N % 2 = 1 := hprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hthree : N % 3 ≠ 0 := by
    intro hz
    have H := (Nat.dvd_prime_two_le hprime (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  apply norm_ratio_tate_le_of_positive_first ζ hζ T hlevel hs g φ hφ ha haN hodd hthree
  intro h0
  exact norm_one_sub_tateVectorUnit_of_second_zero ζ hζ hprime
    ((ZMod.val_eq_zero _).mp h0) (secondColumn_ne_zero hlevel g)

#print axioms norm_ratio_tate_le_of_prime_positive_first

end

end IgusaPrimeRatio
