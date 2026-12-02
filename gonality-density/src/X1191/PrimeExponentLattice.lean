import X1191.PrimeProduct
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The rank of the exponent lattice from Theorem 4.1 at general level. -/

namespace X1191.PrimeProduct
noncomputable section

variable (p : ℕ)

/-- The lattice of the two exponent congruences in the manuscript's indexing. -/
def lattice : Submodule ℤ (Idx p → ℤ) where
  carrier := {e | ∃ s, Admissible p e s}
  zero_mem' := ⟨0, by simp [Admissible]⟩
  add_mem' := by
    rintro a b ⟨s, hs, hsq⟩ ⟨t, ht, htq⟩
    exact ⟨s + t, by simpa [Pi.add_apply, Finset.sum_add_distrib, mul_add, hs, ht],
      by simpa [Pi.add_apply, mul_add, Finset.sum_add_distrib] using dvd_add hsq htq⟩
  smul_mem' := by
    rintro k a ⟨s, hs, hsq⟩
    refine ⟨k * s, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs]
      ring
    · simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ k, ← Finset.mul_sum]
        using dvd_mul_of_dvd_right hsq k

private def scale : (Idx p → ℤ) →ₗ[ℤ] lattice p where
  toFun e := ⟨fun i ↦ 12 * p * e i, ⟨p * ∑ i, e i, by simp [← Finset.mul_sum, mul_assoc], by
    refine ⟨12 * ∑ i, ((i.val + 1 : ℕ) : ℤ)^2 * e i, ?_⟩
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring⟩⟩
  map_add' e f := Subtype.ext (funext fun i ↦ mul_add _ _ _)
  map_smul' n e := Subtype.ext (funext fun i ↦ by
    change 12 * (p : ℤ) * (n * e i) = n * (12 * p * e i)
    ring)

theorem lattice_free : Module.Free ℤ (lattice p) := inferInstance

/-- For every positive level the two congruences cut out a free lattice of full rank. -/
theorem lattice_rank (hp : 0 < p) : Module.finrank ℤ (lattice p) = (p - 1) / 2 := by
  have hdim : Module.finrank ℤ (Idx p → ℤ) = (p - 1) / 2 := by simp [Idx]
  rw [← hdim]
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (lattice p).subtype_injective)
    (LinearMap.finrank_le_finrank_of_injective (f := scale p) ?_)
  intro e f h
  funext j
  have he := congrFun (congrArg Subtype.val h) j
  change 12 * (p : ℤ) * e j = 12 * p * f j at he
  exact mul_left_cancel₀ (by positivity) he

#print axioms lattice_rank
end
end X1191.PrimeProduct
