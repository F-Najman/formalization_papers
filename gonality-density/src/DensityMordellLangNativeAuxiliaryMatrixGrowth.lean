import DensityMordellLangNativeDyadicAuxiliaryMatrix

open Finset Height Height.AdmissibleAbsValues
open scoped BigOperators

namespace GonalityDensity

universe u

theorem card_Sym_le_coordinateBox (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) :
    Fintype.card (Sym α d) ≤ (d+1)^Fintype.card α := by
  classical
  let v (a : Sym α d) (i : α) : Fin (d+1) :=
    ⟨(a : Multiset α).count i, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq a.property)⟩
  have hv : Function.Injective v := by
    intro a b h
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    exact congrArg Fin.val (congrFun h i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective v hv

theorem card_nativeAuxMonomialIndex_le_coordinateBoxes {n N : ℕ} (w : Fin (n+1) → ℕ) (s t : ℕ) :
    Nat.card (nativeAuxMonomialIndex.{u} N w s t) ≤
      ∏ i : Fin (n+1), (weightedAuxiliaryMultidegree w s t i + 1)^(N+2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_pi]
  apply Finset.prod_le_prod
  intro i _
  simpa only [Fintype.card_fin] using card_Sym_le_coordinateBox (Fin (N+2)) (weightedAuxiliaryMultidegree w s t i)

theorem log_numFrameTermCard_le {n N σ : ℕ}
    (w s₀ : Fin (n+1) → ℕ) (s t p : ℕ) :
    Real.log ((max 1 (Nat.card (nativeAuxMonomialIndex.{u} N w s t) *
      ∏ i : Fin n, (max (s₀ i.succ) (s₀ i.castSucc)+1)^(p*σ)) : ℕ) : ℝ) ≤
      (N+2 : ℝ) * ∑ i, (weightedAuxiliaryMultidegree w s t i : ℝ) +
        (p*σ : ℝ) * ∑ i : Fin n, (s₀ i.succ + s₀ i.castSucc : ℕ) := by
  let D (i : Fin (n+1)) := weightedAuxiliaryMultidegree w s t i
  let U (i : Fin (n+1)) := D i + 1
  let V (i : Fin n) := max (s₀ i.succ) (s₀ i.castSucc) + 1
  have hU (i : Fin (n+1)) : 0 < U i := Nat.succ_pos _
  have hV (i : Fin n) : 0 < V i := Nat.succ_pos _
  have hCard : max 1 (Nat.card (nativeAuxMonomialIndex.{u} N w s t) *
       ∏ i : Fin n, (V i)^(p*σ)) ≤
       (∏ i : Fin (n+1), (U i)^(N+2)) * (∏ i : Fin n, (V i)^(p*σ)) := by
    apply max_le
    · exact Nat.succ_le_of_lt (by positivity)
    · exact Nat.mul_le_mul_right _ (card_nativeAuxMonomialIndex_le_coordinateBoxes.{u} w s t)
  have he := Real.log_le_log (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    (show (↑(max 1 (Nat.card (nativeAuxMonomialIndex.{u} N w s t) * ∏ i : Fin n, (V i)^(p*σ))) : ℝ) ≤
      ↑((∏ i : Fin (n+1), (U i)^(N+2)) * (∏ i : Fin n, (V i)^(p*σ))) by exact_mod_cast hCard)
  apply he.trans
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (pow_pos (hU i) (N+2)).ne'),
    Real.log_prod (fun i _ => by exact_mod_cast (pow_pos (hV i) (p*σ)).ne')]
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have hu := Real.log_le_sub_one_of_pos (show 0 < (U i : ℝ) by exact_mod_cast hU i)
    change Real.log (U i : ℝ) ≤ (D i : ℝ)
    exact hu.trans_eq (by simp [U])
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    have hv := Real.log_le_sub_one_of_pos (show 0 < (V i : ℝ) by exact_mod_cast hV i)
    apply hv.trans
    have hh : max (s₀ i.succ) (s₀ i.castSucc) ≤ s₀ i.succ + s₀ i.castSucc :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    change (V i : ℝ) - 1 ≤ _
    have hh' : (↑(max (s₀ i.succ) (s₀ i.castSucc)) : ℝ) ≤
        (↑(s₀ i.succ + s₀ i.castSucc) : ℝ) := by exact_mod_cast hh
    simpa [V] using hh' 

end GonalityDensity

#print axioms GonalityDensity.log_numFrameTermCard_le
