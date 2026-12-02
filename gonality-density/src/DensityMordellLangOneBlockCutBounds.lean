import DensityMordellLangDerivativeOneBlockProjection

/-! # Total degree and height of a one-block cutting equation -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

/-- The sum of the partial degrees bounds the total degree. -/
theorem totalDegree_le_sum_coordinate_degrees {k τ : Type*} [Field k] [Fintype τ]
    (F : MvPolynomial τ k) : F.totalDegree ≤ ∑ j, F.degreeOf j := by
  classical
  apply F.totalDegree_le_degrees_card.trans
  simpa only [degreeOf_def, Multiset.sum_count_eq_card (fun _ _ ↦ Finset.mem_univ _)] using le_rfl (a := F.degrees.card)

variable {k τ : Type*} [Field k] [NumberField k] {s r b : ℕ}

/-- The degree of the actual one-block polynomial is bounded independently of
the multidegrees of the input. Its logarithmic height retains the weight of
its own block. The equation may be any one of the bounded equations obtained
from the isolated projections. -/
theorem oneBlock_cut_degree_and_height (block : τ → Fin b) (w : Fin b → ℕ)
    (e : Fin s ⊕ Fin r ≃ τ) (v : Fin s) (hw : ∀ i, 0 < w i)
    (L M ell : ℕ) (μ h : ℝ) (hμ : 0 ≤ μ)
    (hm : μ * (∏ i : Fin s, (w (block (e (.inl i))) : ℝ)) ≤ ell)
    (F : MvPolynomial (Fin (r+1)) k)
    (Q : MvPolynomial {i // block i = block (e (.inl v))} k)
    (hb : BalancedPrimitiveProjectionBounds v (fun j ↦ w (block (e (.inl j))))
      (fun j ↦ w (block (e (.inr j)))) L M h ell F)
    (he : rename Subtype.val Q = rename (e ∘ projectionCoordinateList v) F)
    (hht : Q.logHeight = F.logHeight) :
    let C : ℝ := (2*s^2 : ℕ)
    let T := totalWeight k
    let d : ℝ := Module.finrank ℚ k
    μ * Q.totalDegree ≤ C^s + r*C^(s-1) ∧
      μ * w (block (e (.inl v))) * Q.logHeight ≤ C^(s-1) *
        (h + T*(Real.log 3 + Real.log (2*M+1)) +
          d*2*Real.log 2*(∑ j : Fin r, w (block (e (.inr j))) : ℕ)) +
        C^s*L*((T+d*2)*Real.log 2) := by
  classical
  intro C T d
  obtain ⟨hparam,hret,hheight⟩ := balanced_projection_after_multiplicity v _ _ L M ell h μ F
    (fun j ↦ hw (block (e (.inl j)))) hm hb
  simp only [Fintype.card_fin] at hparam hret hheight
  refine ⟨?_,by rw [hht]; exact hheight⟩
  have hQdeg : Q.totalDegree ≤ F.totalDegree := by
    have h1 := weightedTotalDegree_rename_of_injective (P := Q) (w := (1 : τ → ℕ)) Subtype.val_injective
    change (rename Subtype.val Q).weightedTotalDegree _ = Q.weightedTotalDegree 1 at h1
    rw [weightedTotalDegree_one, weightedTotalDegree_one] at h1
    rw [← h1, he]
    exact totalDegree_rename_le _ _
  have hj (j : Fin r) : μ * F.degreeOf j.succ ≤ C^(s-1) := by
    by_cases hz : F.degreeOf j.succ = 0
    · rw [hz, Nat.cast_zero, mul_zero]; positivity
    have hinj : Function.Injective (projectionCoordinateList (r := r) v) := by
      intro i l
      refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) l
      · intro _; rfl
      · intro hh; cases hh
      · intro hh; cases hh
      · exact fun hh ↦ congrArg Fin.succ (Sum.inr.inj hh)
    have hdeg := degreeOf_rename_of_injective (p := F) (e.injective.comp hinj) j.succ
    have hv : e (.inr j) ∈ (rename Subtype.val Q).vars := by
      rw [he]
      exact mem_vars_iff_degreeOf_ne_zero.mpr (hdeg ▸ hz)
    obtain ⟨i,_,hev⟩ := mem_vars_rename _ Q hv
    have hj' : block (e (.inr j)) = block (e (.inl v)) := hev ▸ i.property
    have hpar := hparam j
    rw [hj'] at hpar
    have hwpos : (0 : ℝ) < w (block (e (.inl v))) := by exact_mod_cast hw _
    exact (mul_le_mul_iff_left₀ hwpos).mp (by simpa only [mul_right_comm] using hpar)
  have hsum : ∑ j : Fin r, μ * F.degreeOf j.succ ≤ r*C^(s-1) := by
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ ↦ hj j)
  have htot := hQdeg.trans (totalDegree_le_sum_coordinate_degrees F)
  calc μ * Q.totalDegree ≤ μ * (∑ i, F.degreeOf i : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast htot) hμ
       _ = μ * F.degreeOf 0 + ∑ j : Fin r, μ * F.degreeOf j.succ := by
        rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
       _ ≤ C^s + r*C^(s-1) := add_le_add hret hsum

end GonalityDensity

#print axioms GonalityDensity.oneBlock_cut_degree_and_height
