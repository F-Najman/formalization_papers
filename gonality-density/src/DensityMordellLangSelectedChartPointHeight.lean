import TauCeti.NumberTheory.Height.LinearForm
import TauCeti.NumberTheory.Height.NumberField

/-! # Height comparison for the selected chart's linear ratios -/

namespace GonalityDensity

open Height Finset

/-- The actual selected chart center, expressed by ratios of bounded linear
forms, has affine height linear in the original projective point height. -/
theorem logHeightAff_linear_ratio_center_le
    {k α β : Type*} [Field k] [NumberField k] [Fintype α] [Fintype β]
    (x : α → k) (hx : x ≠ 0) (ℓ : α → k) (M : β → α → k)
    (H : ℝ) (hℓ : logHeightAff ℓ ≤ H) (hM : ∀ i, logHeightAff (M i) ≤ H) :
    logHeightAff (fun i => (∑ j, M i j * x j) / ∑ j, ℓ j * x j) ≤
      (2 * Fintype.card β : ℕ) *
        (totalWeight k * Real.log (Nat.card α) + H + Fintype.card α * Height.logHeight x) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi₀ : x i ≠ 0 := hi
  let z := fun j => x j / x i
  have hz : logHeightAff z ≤ (Fintype.card α : ℝ) * Height.logHeight x := by
    refine (Height.logHeightAff_le_sum_logHeight₁ z).trans ?_
    have h := Finset.sum_le_sum (s := (univ : Finset α))
      (fun j _ => Height.logHeight₁_div_le_logHeight x j i)
    simpa [z, Finset.sum_const, nsmul_eq_mul] using h
  let U := totalWeight k * Real.log (Nat.card α) + H + Fintype.card α * Height.logHeight x
  have hlin (m : α → k) (hm : logHeightAff m ≤ H) :
      Height.logHeight₁ (∑ j, m j * z j) ≤ U :=
    (Height.logHeight₁_sum_mul_le m z).trans (by dsimp only [U]; linarith)
  have he (m : α → k) :
      (∑ j, m j * x j) = x i * ∑ j, m j * z j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [z]
    field_simp [hi₀]
  have hratio (j : β) :
      (∑ i, M j i * x i) / ∑ i, ℓ i * x i =
        (∑ i, M j i * z i) / ∑ i, ℓ i * z i := by
    rw [he (M j), he ℓ, mul_div_mul_left _ _ hi]
  refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
  have h : (∑ j : β, Height.logHeight₁ ((∑ i, M j i * x i) / ∑ i, ℓ i * x i)) ≤
      ∑ _ : β, (U + U) := by
    apply Finset.sum_le_sum
    intro j _
    rw [hratio]
    exact (Height.logHeight₁_div_le _ _).trans (add_le_add (hlin (M j) (hM j)) (hlin ℓ hℓ))
  refine h.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card β : ℝ) * (U+U) = _
  push_cast
  ring

/-- The affine height cap for an integer linear form whose coefficient
absolute values are uniformly bounded. -/
theorem logHeightAff_nat_row_le {k α : Type*} [Field k] [NumberField k] [Fintype α]
    (c : α → ℕ) (B : ℕ) (hc : ∀ i, c i ≤ B) :
    logHeightAff (fun i => (c i : k)) ≤
      (Fintype.card α : ℝ) * totalWeight k * Real.log (B+1) := by
  classical
  refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
  calc
    _ ≤ ∑ _ : α, (totalWeight k : ℝ) * Real.log (B+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [NumberField.logHeight₁_natCast, ← NumberField.totalWeight_eq_finrank]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hz : c i = 0
      · simp only [hz, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B by positivity])
      · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
        exact_mod_cast (hc i).trans (Nat.le_succ B)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

#print axioms logHeightAff_linear_ratio_center_le
#print axioms logHeightAff_nat_row_le

end GonalityDensity
