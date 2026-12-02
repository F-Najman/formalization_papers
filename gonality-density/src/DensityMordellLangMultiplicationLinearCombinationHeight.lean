import DensityMordellLangCriticalLayerMultiplicationHeight
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues TauCeti

/-- Bounded integer linear combinations of multiplication lifts preserve
the joint affine coefficient bound up to the logarithm of the coefficient
sum. The common denominator can be included in the output coefficient
tuple at the same cost. -/
theorem logHeightAff_linear_combination_multiplication_coefficients_le
    {k σ ι J U V : Type*} [Field k] [NumberField k] [Fintype ι] [Finite U] [Finite V]
    (δ : MvPolynomial σ k) (M : ι → Matrix J J (MvPolynomial σ k))
    (x : U → k)
    (hδ : ∀ a, δ.coeff a = 0 ∨ ∃ u, δ.coeff a = x u)
    (hM : ∀ l i j a, (M l i j).coeff a = 0 ∨ ∃ u, (M l i j).coeff a = x u)
    (c : ι → ℕ) (Q : ℕ) (hQ : 1 ≤ Q) (hc : ∑ l, c l ≤ Q)
    (idx : V → Option (J × J)) (a : V → (σ →₀ ℕ)) :
    let T (i j : J) := ∑ l, C (c l : k) * M l i j
    let y := fun v ↦ ((idx v).elim δ fun p ↦ T p.1 p.2).coeff (a v)
    Height.logHeightAff y ≤ totalWeight k * Real.log Q + Height.logHeightAff x := by
  intro T y
  classical
  let X (w : AbsoluteValue k ℝ) := max (⨆ u, w (x u)) 1
  have hn (w : AbsoluteValue k ℝ) : 0 ≤ X w := zero_le_one.trans (le_max_right _ _)
  have he (w : AbsoluteValue k ℝ) {a : k} (ha : a = 0 ∨ ∃ u, a = x u) :
      w a ≤ X w := (coefficient_le_tupleSup w x ha).trans (le_max_left _ _)
  have hC : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  apply (logHeightAff_le_of_local_affineFactor_pow x y Q hC 1 ?_ ?_).trans_eq
  · simp
  · intro w hw v
    rw [pow_one]
    cases h : idx v with
    | none =>
      simpa only [y,h,Option.elim_none] using
        (he w (hδ (a v))).trans (le_mul_of_one_le_left (hn w) hC)
    | some p =>
      simp only [y,h, Option.elim_some,T,MvPolynomial.coeff_sum,coeff_C_mul]
      apply (w.sum_le _ _).trans
      calc
        _ ≤ ∑ l : ι, (c l : ℝ) * X w := by
          apply Finset.sum_le_sum
          intro l _
          rw [map_mul]
          have hcast (m : ℕ) : w (m : k) ≤ (m : ℝ) := by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Nat.cast_succ, Nat.cast_succ]
              apply (w.add_le _ _).trans
              simpa using add_le_add_right ih 1
          have hc₁ := hcast (c l)
          exact mul_le_mul hc₁ (he w (hM l p.1 p.2 (a v))) (w.nonneg _) (by positivity)
        _ ≤ (Q : ℝ) * X w := by
          rw [← Finset.sum_mul, ← Nat.cast_sum]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hn w)
  · intro w v
    rw [pow_one]
    cases h : idx v with
    | none => simpa only [y,h,Option.elim_none] using he w.val (hδ (a v))
    | some p =>
      simp only [y,h,Option.elim_some,T,MvPolynomial.coeff_sum,coeff_C_mul]
      have hna := isNonarchimedean _ w.property
      apply abv_nonarchimedean_sum_le_const w.val hna _ _ (hn _)
      intro l _
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left (he w.val (hM l p.1 p.2 (a v))) (w.val.nonneg _)).trans
        (mul_le_of_le_one_left (hn _) (hna.apply_natCast_le_one (n := c l) (by simp) (map_one _)))

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_linear_combination_multiplication_coefficients_le
