import IgusaWildDegreeBound

/-! # Gonality growth forced by one totally ramified supersingular place -/

open TauCeti
open scoped IntermediateField
namespace IgusaWildDegreeBound
noncomputable section

/-- A gonality minimizer either descends, multiplying its degree by p, or incurs the
single-place non-descent bound. Both give the next power of p. -/
theorem gonality_step {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F]
    [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    (hL : IsFunctionField K L) (p n : ℕ) (hp : p.Prime) (hd : Module.finrank F L = p)
    (hbound : ∀ z : L, z ∉ Set.range (algebraMap F L) →
      p^(2*(n+1)) ≤ 2*Module.finrank K⟮z⟯ L)
    (hprev : p^n ≤ gonality K F) : p^(n+1) ≤ gonality K L := by
  obtain ⟨z,ht,hg⟩ := exists_finrank_adjoin_eq_gonality hL
  by_cases hm : z ∈ Set.range (algebraMap F L)
  · obtain ⟨w,rfl⟩ := hm
    have hw : Transcendental K w := (transcendental_algebraMap_iff (algebraMap F L).injective).mp ht
    rw [← hg, IntermediateField.finrank_adjoin_simple_algebraMap, hd, pow_succ]
    exact Nat.mul_le_mul_right _ (hprev.trans (gonality_le_finrank_adjoin hw))
  · have H := hbound z hm
    rw [hg, two_mul, pow_add] at H
    have htwo : 2 ≤ p^(n+1) := hp.two_le.trans (Nat.le_self_pow (by omega) _)
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ htwo).trans H) (by decide : 0 < 2)

end
end IgusaWildDegreeBound
