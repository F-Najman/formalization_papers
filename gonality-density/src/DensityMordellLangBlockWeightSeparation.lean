import DensityMordellLangDerivativeBlockProduct
import Mathlib.Order.Fin.Basic

/-! # The single adjacent-weight ratio in the Vojta inequality suffices for block separation -/

namespace GonalityDensity

open Finset

/-- A single separation constant works in every codimension up to the
number of affine coordinates. -/
theorem exists_projection_separation_constant (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s ≤ N,
      (((2*s^2 : ℕ) : ℝ)^(s-1)) < θ^s * C := by
  classical
  have hex (s : ℕ) : ∃ c : ℕ, ((2*s^2 : ℕ) : ℝ)^(s-1) < θ^s * c := by
    obtain ⟨c,hc⟩ := exists_nat_gt ((((2*s^2 : ℕ) : ℝ)^(s-1)) / θ^s)
    exact ⟨c,by simpa only [mul_comm] using (div_lt_iff₀ (pow_pos hθ s)).mp hc⟩
  choose c hc using hex
  let C := max 1 ((range (N+1)).sup c)
  refine ⟨C,le_max_left _ _,fun s hs ↦ (hc s).trans_le ?_⟩
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hθ.le _)
  exact_mod_cast (le_sup (f := c) (mem_range.mpr (Nat.lt_succ_of_le hs))).trans (le_max_right 1 _)

/-- Adjacent ratios for the decreasing abelian weights bound all pairwise
ratios. The reversed squared weights are the increasing polynomial block
budgets. An arbitrary common positive tensor power cancels. -/
theorem separated_square_weights_of_adjacent_ratios {m N C : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hC : 1 ≤ C)
    (hsep : ∀ s ≤ N, ((2*s^2 : ℕ) : ℝ)^(s-1) < θ^s * C)
    (a : Fin (m+1) → ℕ) (ha : ∀ i, 0 < a i)
    (hgap : ∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ) / a i.succ)
    (D : ℕ) (hD : 0 < D) :
    let w := fun i : Fin (m+1) ↦ D * (a i.rev)^2
    ∀ s ≤ N, ∀ i j : Fin (m+1), j < i →
      ((2*s^2 : ℕ) : ℝ)^(s-1) * w j < θ^s * w i := by
  intro w
  have hadj (i : Fin m) : C * a i.succ ≤ a i.castSucc := by
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast ha i.succ : (0 : ℝ) < a i.succ)).mp (hgap i)
  have hanti : Antitone a := Fin.antitone_iff_succ_le.mpr (fun i ↦
    (Nat.le_mul_of_pos_left _ (by omega : 0 < C)).trans (hadj i))
  have hpair (x y : Fin (m+1)) (hxy : x < y) : C * a y ≤ a x := by
    let l : Fin m := ⟨x.val, by have := y.isLt; change x.val < y.val at hxy; omega⟩
    have hl : l.succ ≤ y := by change x.val + 1 ≤ y.val; exact hxy
    exact (Nat.mul_le_mul_left C (hanti hl)).trans (hadj l)
  intro s hs i j hji
  have hg := hpair i.rev j.rev (Fin.rev_lt_rev.mpr hji)
  have hsmall : a j.rev ≤ a i.rev := hanti (Fin.rev_lt_rev.mpr hji).le
  have hsquare : C * w j ≤ w i := by
    change C * (D * a j.rev ^ 2) ≤ D * a i.rev ^ 2
    calc C * (D * a j.rev ^ 2) = D * ((C * a j.rev) * a j.rev) := by ring
         _ ≤ D * (a i.rev * a i.rev) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hg hsmall)
         _ = _ := by ring
  have hwpos : 0 < w j := Nat.mul_pos hD (pow_pos (ha _) _)
  calc ((2*s^2 : ℕ) : ℝ)^(s-1) * w j < (θ^s * C) * w j :=
         mul_lt_mul_of_pos_right (hsep s hs) (by exact_mod_cast hwpos)
       _ = θ^s * (C * w j : ℕ) := by push_cast; ring
       _ ≤ θ^s * w i := mul_le_mul_of_nonneg_left (by exact_mod_cast hsquare) (pow_nonneg hθ.le _)

end GonalityDensity

#print axioms GonalityDensity.exists_projection_separation_constant
#print axioms GonalityDensity.separated_square_weights_of_adjacent_ratios
