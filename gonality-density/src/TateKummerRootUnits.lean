import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Differences between distinct powers of a tame cyclotomic root
-/

open Polynomial

namespace NajmanSupersingular.YOneModel

/-- If the level is invertible, powers of a cyclotomic root with nonzero exponents modulo
the level differ from one by a unit. This applies over the universal cyclotomic coefficient
algebra and at every prime over 3 when 3 is prime to the level. -/
theorem isUnit_one_sub_pow_of_cyclotomic_root {R : Type*} [CommRing R]
    {N : ℕ} (hN : IsUnit (N : R)) {ζ : R} (hζ : (cyclotomic N R).IsRoot ζ)
    {b : ℕ} (hb : ¬ N ∣ b) : IsUnit (1 - ζ ^ b) := by
  by_contra hu
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  have hr := ((isRoot_cyclotomic_iff_forall_isPrimitiveRoot hN).mp hζ).2 m hm.isPrime
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_one, map_pow, sub_eq_zero] at he
  exact hb ((hr.pow_eq_one_iff_dvd b).mp he.symm)

#print axioms isUnit_one_sub_pow_of_cyclotomic_root

end NajmanSupersingular.YOneModel
