import DensityMordellLangDerivativeHeightBudget
import DensityMordellLangDegreeParameterCuts

/-! # Weight-independent total degree and scaled height of a one-block equation -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

private theorem exists_uniform_projection_power_bound (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s ≤ N, let C : ℝ := (2*s^2 : ℕ)
      C^s ≤ θ^s * R ∧ C^(s-1) ≤ θ^s * R := by
  let c (s : ℕ) : ℝ := (2*s^2 : ℕ)
  let f (s : ℕ) : ℝ := max (c s ^ s) (c s ^ (s-1)) / θ^s
  have hf (s : ℕ) : 0 ≤ f s := by dsimp [f,c]; positivity
  let R := ∑ s ∈ range (N+1), f s
  refine ⟨R,sum_nonneg (fun s _ ↦ hf s),?_⟩
  intro s hs
  have h := single_le_sum (s := range (N+1)) (f := f) (fun s _ ↦ hf s)
    (mem_range.mpr (Nat.lt_succ_of_le hs))
  have h' : max (c s ^ s) (c s ^ (s-1)) ≤ θ^s * R := by
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hθ s)).mp h
  exact ⟨(le_max_left _ _).trans h', (le_max_right _ _).trans h'⟩

/-- After division by the original local multiplicity, the one-block cutting
polynomial has uniformly bounded degree. Its height multiplied by the
weight of that block is at most a constant times the height plus the largest
degree budget of the original polynomial. The constant is chosen before the
polynomials, the weights, and the coordinate partition. -/
theorem uniform_oneBlock_cut_bounds {k τ : Type*} [Field k] [NumberField k] [Fintype τ]
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {s r b : ℕ} (e : Fin s ⊕ Fin r ≃ τ) (block : τ → Fin b)
      (w : Fin b → ℕ) (_ : ∀ i, 0 < w i) (v : Fin s) (ell L : ℕ) (P : MvPolynomial τ k),
      (∀ i, P.degreeOf i ≤ w (block i)) → (∀ j, w j ≤ L) →
      θ^s * (∏ i : Fin s, (w (block (e (.inl i))) : ℝ)) ≤ ell →
      ∀ (F : MvPolynomial (Fin (r+1)) k) (Q : MvPolynomial {i // block i = block (e (.inl v))} k),
        BalancedPrimitiveProjectionBounds v (fun j ↦ w (block (e (.inl j))))
          (fun j ↦ w (block (e (.inr j)))) L (derivativeCutSupportBound P)
          (derivativeCutHeightBound P (degreeComponentBudget (Nat.card τ) P.totalDegree)) ell F →
        rename Subtype.val Q = rename (e ∘ projectionCoordinateList v) F →
        Q.logHeight = F.logHeight →
        (Q.totalDegree : ℝ) ≤ A ∧
          w (block (e (.inl v))) * Q.logHeight ≤ A * (P.logHeight+L+1) := by
  classical
  let N := Fintype.card τ
  obtain ⟨R,hR,hpow⟩ := exists_uniform_projection_power_bound N hθ
  obtain ⟨B,hB,hcost⟩ := exists_uniform_derivative_height_cost (k := k) (τ := τ)
  let A := 1+R*(1+N+B)
  have hN : (0 : ℝ) ≤ N := by positivity
  have hRB : R*B ≤ A := by dsimp [A]; nlinarith only [hR, mul_nonneg hR hN]
  have hA : 1 ≤ A := by dsimp [A]; nlinarith only [hR, mul_nonneg hR hN, mul_nonneg hR (by linarith : 0 ≤ B)]
  refine ⟨A,hA,?_⟩
  intro s r b e block w hw v ell L P hdegree hL hm F Q hb he hht
  let c := degreeComponentBudget (Nat.card τ) P.totalDegree
  have hc : 0 < c := by dsimp [c,degreeComponentBudget]; positivity
  have hc' : c ≤ (N+1)^N * ((N+1)^2*(P.totalDegree+1))^(N*N) := by
    simp [c,N,degreeComponentBudget,Nat.card_eq_fintype_card]
  have hs : s ≤ N := by
    simpa [N] using Fintype.card_le_of_injective (fun i : Fin s ↦ e (.inl i)) (e.injective.comp Sum.inl_injective)
  have hr : r ≤ N := by
    simpa [N] using Fintype.card_le_of_injective (fun i : Fin r ↦ e (.inr i)) (e.injective.comp Sum.inr_injective)
  have hr' : (r:ℝ) ≤ N := by exact_mod_cast hr
  let δ := ∑ j : Fin r, w (block (e (.inr j)))
  have hδ : δ ≤ N*L := by
    apply le_trans _ (Nat.mul_le_mul_right L hr)
    simpa [δ] using sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ ↦ hL (block (e (.inr j))))
  let T : ℝ := totalWeight k
  let d : ℝ := Module.finrank ℚ k
  let H := derivativeCutHeightBound P c
  let M := derivativeCutSupportBound P
  let X := H + T*(Real.log 3+Real.log (2*(M:ℝ)+1)) + d*2*Real.log 2*δ
  let Y := (T+d*2)*Real.log 2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by
    dsimp [H,derivativeCutHeightBound]
    apply add_nonneg P.logHeight_nonneg (mul_nonneg hT _)
    apply add_nonneg (Real.log_nonneg (by exact_mod_cast hc)) (by positivity)
  have hlogM : 0 ≤ Real.log (2*(M:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hh : X + L*Y ≤ B*(P.logHeight+L+1) :=
    hcost P c L hc (fun i ↦ (hdegree i).trans (hL _)) hc' δ hδ
  obtain ⟨hdeg,hheight⟩ := oneBlock_cut_degree_and_height block w e v hw L M ell (θ^s) H
    (pow_nonneg hθ.le s) hm F Q hb he hht
  obtain ⟨hC,hC'⟩ := hpow s hs
  let C : ℝ := (2*s^2 : ℕ)
  have hθs := pow_pos hθ s
  constructor
  · apply (mul_le_mul_iff_right₀ hθs).mp
    calc θ^s * Q.totalDegree ≤ C^s + r*C^(s-1) := hdeg
         _ ≤ θ^s*R + N*(θ^s*R) := by gcongr
         _ ≤ θ^s*A := by
           rw [show θ^s*R+N*(θ^s*R) = θ^s*(R*(1+N)) by ring]
           apply mul_le_mul_of_nonneg_left _ hθs.le
           dsimp [A]; nlinarith only [mul_nonneg hR (by linarith : 0 ≤ B)]
  · apply (mul_le_mul_iff_right₀ hθs).mp
    calc θ^s * (w (block (e (.inl v))) * Q.logHeight) ≤ C^(s-1)*X + C^s*L*Y := by
           rw [← mul_assoc]; exact hheight
         _ ≤ (θ^s*R)*X + (θ^s*R)*L*Y := by gcongr
         _ = θ^s*(R*(X+L*Y)) := by ring
         _ ≤ θ^s*(A*(P.logHeight+L+1)) := by
           apply mul_le_mul_of_nonneg_left _ hθs.le
           calc R*(X+L*Y) ≤ R*(B*(P.logHeight+L+1)) := mul_le_mul_of_nonneg_left hh hR
                _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hRB (by have := P.logHeight_nonneg; positivity)

end GonalityDensity

#print axioms GonalityDensity.uniform_oneBlock_cut_bounds
