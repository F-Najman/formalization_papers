import DensityMordellLangWeightedFrameGap

/-! # The small-frame inequality with the actual chart and numerator costs -/

open Finset

namespace GonalityDensity

/-- Each endpoint occurs at most twice in the sum of adjacent edges. -/
theorem adjacentWeightedSum_le_twice {n : ℕ} (h : Fin (n+1) → ℝ)
    (hh : ∀ i, 0 ≤ h i) :
    (∑ i : Fin n, (h i.castSucc + h i.succ)) ≤ 2 * ∑ i, h i := by
  rw [← sum_adjacentFactorMultiplicity,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (hh i)
  unfold adjacentFactorMultiplicity
  split_ifs <;> norm_num

/-- Each endpoint occurs at least once when there is an edge. -/
theorem sum_le_adjacentWeightedSum {n : ℕ} (hn : 0 < n) (h : Fin (n+1) → ℝ)
    (hh : ∀ i, 0 ≤ h i) :
    (∑ i, h i) ≤ ∑ i : Fin n, (h i.castSucc + h i.succ) := by
  rw [← sum_adjacentFactorMultiplicity]
  apply Finset.sum_le_sum
  intro i _
  nth_rw 1 [← one_mul (h i)]
  apply mul_le_mul_of_nonneg_right _ (hh i)
  exact_mod_cast adjacentFactorMultiplicity_pos hn i

/-- The arithmetic budget uses only the input coefficient bound, the fixed
coordinate-frame costs, and the bound on the implicit equation data.
It is independent of the ray, weights, cuts, and point. -/
def concreteChartUniformLoss (M L V U J E C : ℝ) : ℝ :=
  M + L + 4*V + 4*U + J + E*C

/-- The reciprocal index threshold can be fixed using only the uniform
loss constant and the positive auxiliary slack. -/
theorem exists_concreteChart_index {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ*K ≤ ε/2 := by
  let θ := min 1 (ε/(2*(K+1)))
  have hK' : 0 < 2*(K+1) := by positivity
  refine ⟨θ,lt_min (by norm_num) (div_pos hε hK'),min_le_left _ _,?_⟩
  have hh := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (ε/(2*(K+1)))) hK
  apply hh.trans
  rw [div_mul_eq_mul_div, div_le_iff₀ hK']
  nlinarith only [hε.le]

/-- Failure of the actual chart threshold bounds a weighted point coordinate.
The coefficient budget is for the original normalized tuple, and the affine
substitution and derivative losses are charged here at their actual degrees. -/
theorem exists_coordinate_le_of_concrete_small_frame_gap
    {n : ℕ} (hn : 0 < n) (w : Fin (n+1) → ℕ) (s t d : ℕ)
    (hs : 0 < s) (ht : t ≤ 2*s) (hd : d ≤ s)
    (h c g V' J' E' z : Fin (n+1) → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hc : ∀ i, 1 ≤ c i) (hz : ∀ i, 0 ≤ z i)
    (M L V U J E C W ε θ F Δ coeff : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hJ : 0 ≤ J) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hε : 0 < ε) (hθ : 0 ≤ θ)
    (hθ' : θ * concreteChartUniformLoss M L V U J E C ≤ ε/2)
    (ht' : ε * s ≤ t)
    (hg : ∀ i, g i ≤ h i + U)
    (hV' : ∀ i, V' i ≤ V)
    (hJ' : ∀ i, J' i ≤ J) (hE' : ∀ i, E' i ≤ E)
    (hz' : ∀ i, z i ≤ C * (h i + c i)) :
    let R := weightedAuxiliaryMultidegree w s t
    let H := ∑ i, (w i : ℝ)^2 * c i
    let T := ∑ i : Fin n, ((w i.castSucc : ℝ)^2 * h i.castSucc + (w i.succ : ℝ)^2 * h i.succ)
    let S := ∑ i, (w i : ℝ)^2
    let K := concreteChartUniformLoss M L V U J E C
    (s : ℝ)*(2*T-Δ-W*H) ≤ F →
    coeff ≤ s*L*H →
    F ≤ (M/5)*(∑ i : Fin (n+1), ((R i : ℝ) + (d : ℝ) * (w i : ℝ)^2)) + coeff +
      (∑ i, (R i : ℝ) * V' i) + (∑ i, (R i : ℝ) * g i) +
      θ * (∑ i, ((d * (w i)^2 : ℕ) : ℝ) * (J' i + E' i*z i)) →
    ∃ j, (w j : ℝ)^2*h j ≤ (2/ε)*Δ + ((2/ε)*(W+2*K+θ*K))*H := by
  intro R H T S K hFrame hCoeff hSmall
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hd₀ : (d : ℝ) ≤ s := by exact_mod_cast hd
  have ht₀ : (t : ℝ) ≤ 2*s := by exact_mod_cast ht
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (zero_le_one.trans (hc i))
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (w i : ℝ)
  have hS : S ≤ H := Finset.sum_le_sum fun i _ => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hc i) (sq_nonneg (w i : ℝ)) 
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (sq_nonneg _) (hh _)) (mul_nonneg (sq_nonneg _) (hh _))
  have hsumT : (∑ i, (w i : ℝ)^2 * h i) ≤ T :=
    sum_le_adjacentWeightedSum hn _ (fun i => mul_nonneg (sq_nonneg _) (hh i))
  have hR : (∑ i, (R i : ℝ)) ≤ 4*s*S := by
    have q := weighted_numerator_chart_height_le w s t ht
      (fun _ => (0:ℝ)) (fun _ => 1) (fun _ => 1) (by simp)
    simp only [mul_zero,add_zero,zero_add,mul_one,Finset.sum_const_zero] at q
    have hAdj := adjacentWeightedSum_le_twice (fun i => (w i : ℝ)^2) (fun _ => sq_nonneg _)
    have h := mul_le_mul_of_nonneg_left hAdj (sub_nonneg.mpr ht₀)
    calc
      _ ≤ _ := q
      _ ≤ (2*(s:ℝ)-t)*(2*S) := h
      _ ≤ 4*s*S := by
        have hts : 0 ≤ (t : ℝ)*S := mul_nonneg (Nat.cast_nonneg _) hS₀
        nlinarith only [hts]
  have hspill : (∑ i, (R i : ℝ)*V' i) ≤ 4*s*H*V := by
    calc
      _ ≤ ∑ i, (R i : ℝ)*V := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hV' i) (Nat.cast_nonneg _)
      _ = (∑ i, (R i : ℝ))*V := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hR.trans
        (mul_le_mul_of_nonneg_left hS (by positivity))) hV
  have hcount : (M/5)*(∑ i : Fin (n+1), ((R i : ℝ) + (d : ℝ)*(w i : ℝ)^2)) ≤ s*M*H := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have h := add_le_add (hR.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
      (mul_le_mul hd₀ hS (Finset.sum_nonneg fun i _ => sq_nonneg (w i : ℝ)) hs₀.le)
    have h₂ := mul_le_mul_of_nonneg_left h (div_nonneg hM (by norm_num : (0:ℝ) ≤ 5))
    convert h₂ using 1 <;> ring
  have hnum : (∑ i, (R i : ℝ)*g i) ≤ (2*(s:ℝ)-t)*T+s*K*H := by
    have h := weighted_numerator_chart_height_le w s t ht h g (fun _ => U) hg
    have hAdj := adjacentWeightedSum_le_twice (fun i => (w i : ℝ)^2*U)
      (fun _ => mul_nonneg (sq_nonneg _) hU)
    rw [← Finset.sum_mul] at hAdj
    have h₂ := mul_le_mul_of_nonneg_left hAdj (sub_nonneg.mpr ht₀)
    have h₃ : (2*(s:ℝ)-t)*(2*(S*U)) ≤ s*K*H := by
      have hh := mul_le_mul_of_nonneg_right hS (mul_nonneg hs₀.le hU)
      have h₄ := mul_nonneg (by positivity : (0:ℝ) ≤ (t:ℝ)) (mul_nonneg hS₀ hU)
      have hk : 4*U ≤ K := by dsimp [K,concreteChartUniformLoss]; nlinarith [mul_nonneg hE hC]
      nlinarith [mul_le_mul_of_nonneg_right hk (mul_nonneg hs₀.le hH)]
    linarith
  have hCtot : (M/5)*(∑ i : Fin (n+1), ((R i : ℝ) + (d : ℝ)*(w i : ℝ)^2)) + coeff +
      (∑ i, (R i : ℝ)*V' i) ≤ s*K*H := by
    have hK : M+L+4*V ≤ K := by dsimp [K,concreteChartUniformLoss]; nlinarith [mul_nonneg hE hC]
    nlinarith [mul_le_mul_of_nonneg_right hK (mul_nonneg hs₀.le hH)]
  have hder : (∑ i, ((d * (w i)^2 : ℕ) : ℝ)*(J' i + E' i*z i)) ≤ s*K*(T+H) := by
    have h₁ (i : Fin (n+1)) : J' i + E' i*z i ≤ (J+E*C)*(h i+c i) := by
      have hd' := add_le_add (hJ' i) (mul_le_mul (hE' i) (hz' i) (hz i) hE)
      have hh' := mul_le_mul_of_nonneg_left (show 1 ≤ h i+c i by linarith [hh i,hc i]) hJ
      nlinarith
    have h₂ : (∑ i, (w i : ℝ)^2 * (h i+c i)) ≤ T+H := by
      simp only [mul_add,Finset.sum_add_distrib]
      exact add_le_add_left hsumT H
    calc
      _ ≤ ∑ i, ((d * (w i)^2 : ℕ) : ℝ)*((J+E*C)*(h i+c i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (Nat.cast_nonneg _)
      _ = (d : ℝ)*(J+E*C)*(∑ i, (w i : ℝ)^2*(h i+c i)) := by
        simp only [Finset.mul_sum,Nat.cast_mul,Nat.cast_pow]
        apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ s*K*(T+H) := by
        apply mul_le_mul _ h₂
        · exact Finset.sum_nonneg fun i _ =>
            mul_nonneg (sq_nonneg _) (add_nonneg (hh i) (zero_le_one.trans (hc i)))
        · apply mul_nonneg hs₀.le
          dsimp [K,concreteChartUniformLoss]; positivity
        · apply mul_le_mul hd₀ _ (by positivity) hs₀.le
          dsimp [K,concreteChartUniformLoss]; linarith
  have hf := weighted_height_le_of_small_frame_gap hs₀ hε hT hθ ht' hθ' hFrame hnum hCtot hder hSmall
  refine ⟨0,?_⟩
  have hj : (w 0 : ℝ)^2*h 0 ≤ T :=
    (Finset.single_le_sum (f := fun i => (w i : ℝ)^2*h i)
      (fun i _ => mul_nonneg (sq_nonneg _) (hh i)) (Finset.mem_univ _)).trans hsumT
  exact hj.trans (hf.trans_eq (by ring))

#print axioms exists_coordinate_le_of_concrete_small_frame_gap

end GonalityDensity
