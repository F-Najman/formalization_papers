import IgusaTameGenusPrimeBound
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# From prime-level cusp pole data to geometric gonality

Once a nonzero modular function's pole places are embedded into the cusp rows
with positive first coordinate, the Tate local bounds control its degree.
-/

open TauCeti IgusaGonality
open scoped Finset

namespace IgusaTameGenus

noncomputable section

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

/-- At odd level, summing over positive first cusp coordinates and all second coordinates
gives the prime-level budget. -/
theorem sum_cuspPoleBound_product {N : ℕ} (hodd : N % 2 = 1) :
    ∑ c ∈ (Finset.range (N / 2) ×ˢ Finset.range N), cuspPoleBound N (c.1 + 1) c.2 =
      primePoleBudget N := by
  rw [Finset.sum_product]
  unfold primePoleBudget
  apply Finset.sum_congr rfl
  intro i hi
  have ha : i + 1 ≤ N / 2 := by have := Finset.mem_range.mp hi; omega
  have hN : N = 2 * (N / 2) + 1 := by omega
  simpa only [← hN] using sum_cuspPoleBound (m := N / 2) ha

/-- Place contributions are controlled by any injective cusp labeling of the pole support
with the stated bounds on the local orders. -/
theorem degree_poles_le_primePoleBudget (hF : IsFunctionField K F) (z : Fˣ) {N : ℕ}
    (hodd : N % 2 = 1)
    (label : Place K F → ℕ × ℕ)
    (hlabel : Set.InjOn label (Divisor.poles hF z).support)
    (hmemory : ∀ P ∈ (Divisor.poles hF z).support, (label P).1 < N / 2 ∧ (label P).2 < N)
    (hord : ∀ P ∈ (Divisor.poles hF z).support,
      -P.ord (z : F) ≤ (cuspPoleBound N ((label P).1 + 1) (label P).2 : ℤ)) :
    Divisor.degree (Divisor.poles hF z) ≤ (primePoleBudget N : ℤ) := by
  classical
  rw [Divisor.degree_eq_sum_support, ← sum_cuspPoleBound_product hodd, Nat.cast_sum]
  apply Finset.sum_le_sum_of_injOn label hlabel
  · intro c hc
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact hmemory P hP
  · intro P hP
    rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one, mul_one]
    change (Divisor.poles hF z).coeff P ≤ _
    rw [Divisor.coeff_poles]
    exact max_le (hord P hP) (Int.natCast_nonneg _)
  · intro c _ _
    exact Int.natCast_nonneg _

open scoped IntermediateField in
/-- A function having a genuine pole and the prescribed prime-level cusp bounds yields
the strict tame gonality bound needed for Proposition 7.6. -/
theorem twentyFour_mul_gonality_lt_principalIndex_of_cuspPoleBounds
    (hF : IsFunctionField K F) (z : Fˣ) {N : ℕ} (hprime : N.Prime) (hN : 7 ≤ N)
    (hex : ∃ P : Place K F, P.ord (z : F) < 0)
    (label : Place K F → ℕ × ℕ)
    (hlabel : Set.InjOn label (Divisor.poles hF z).support)
    (hmemory : ∀ P ∈ (Divisor.poles hF z).support, (label P).1 < N / 2 ∧ (label P).2 < N)
    (hord : ∀ P ∈ (Divisor.poles hF z).support,
      -P.ord (z : F) ≤ (cuspPoleBound N ((label P).1 + 1) (label P).2 : ℤ)) :
    24 * gonality K F < principalIndex N := by
  obtain ⟨P, hP⟩ := hex
  have hz : Transcendental K (z : F) := P.transcendental_of_ord_ne_zero hP.ne
  have hodd : N % 2 = 1 := by
    obtain ⟨m, hm⟩ := hprime.odd_of_ne_two (by omega)
    omega
  have hd := degree_poles_le_primePoleBudget hF z hodd label hlabel hmemory hord
  rw [Divisor.degree_poles hF z hz] at hd
  have hb : Module.finrank K⟮(z : F)⟯ F ≤ primePoleBudget N := by exact_mod_cast hd
  exact (Nat.mul_le_mul_left 24 ((gonality_le_finrank_adjoin hz).trans hb)).trans_lt
    (twentyFour_mul_primePoleBudget_lt_principalIndex hprime hN)

#print axioms degree_poles_le_primePoleBudget
#print axioms twentyFour_mul_gonality_lt_principalIndex_of_cuspPoleBounds

end

end IgusaTameGenus
