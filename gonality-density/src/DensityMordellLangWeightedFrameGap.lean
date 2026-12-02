import DensityMordellLangSharpChartFrameHeight
import DensityMordellLangWeightedAuxiliaryFrame
import DensityMordellLangVojtaReciprocalJets

/-! # The loss in the local index estimate compared with the height of the sum frame -/

open Finset Height AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

/-- Count a weighted quantity at both endpoints of each adjacent edge. -/
theorem sum_adjacentFactorMultiplicity {n : ℕ} (f : Fin (n+1) → ℝ) :
    ∑ i, (adjacentFactorMultiplicity i : ℝ)*f i =
      ∑ i : Fin n, (f i.castSucc + f i.succ) := by
  let l (i : Fin (n+1)) : ℝ := if 0 < i.val then 1 else 0
  let r (i : Fin (n+1)) : ℝ := if i.val < n then 1 else 0
  have he (i) : (adjacentFactorMultiplicity i : ℝ) = l i + r i := by
    simp [adjacentFactorMultiplicity,l,r]
  simp only [he,add_mul,sum_add_distrib]
  rw [Fin.sum_univ_succ (fun i ↦ l i * f i), Fin.sum_univ_castSucc (fun i ↦ r i * f i)]
  simp [l,r,add_comm]

/-- Sharp upper bound for the growing numerator term on affine ratio
charts. The coefficient on the point height is the external multidegree. -/
theorem weighted_numerator_chart_height_le {n : ℕ} (w : Fin (n+1) → ℕ)
    (s t : ℕ) (ht : t ≤ 2*s) (h g err : Fin (n+1) → ℝ)
    (hg : ∀ i, g i ≤ h i + err i) :
    ∑ i, (weightedAuxiliaryMultidegree w s t i : ℝ)*g i ≤
      (2*(s:ℝ)-t)*(∑ i : Fin n, ((w i.castSucc : ℝ)^2*h i.castSucc +
        (w i.succ : ℝ)^2*h i.succ)) +
      (2*(s:ℝ)-t)*(∑ i : Fin n, ((w i.castSucc : ℝ)^2*err i.castSucc +
        (w i.succ : ℝ)^2*err i.succ)) := by
  have hf (z : Fin (n+1) → ℝ) :
      ∑ i, (weightedAuxiliaryMultidegree w s t i : ℝ)*z i =
        (2*(s:ℝ)-t)*(∑ i : Fin n, ((w i.castSucc : ℝ)^2*z i.castSucc +
          (w i.succ : ℝ)^2*z i.succ)) := by
    rw [← sum_adjacentFactorMultiplicity (fun i ↦ (w i : ℝ)^2*z i),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [weightedAuxiliaryMultidegree,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_ofNat,Nat.cast_pow]
    ring
  calc _ ≤ ∑ i, (weightedAuxiliaryMultidegree w s t i : ℝ)*(h i + err i) :=
          Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hg i) (Nat.cast_nonneg _))
       _ = _ := by simp only [mul_add,sum_add_distrib,hf]

/-- If the sum-frame height fails the high-index threshold then the
weighted sum of point heights is bounded by the difference and the cut
cost. The choice of index here is independent of the ray and weights. -/
theorem weighted_height_le_of_small_frame_gap
    {s t θ ε K T Δ H E F count coeffs numer deriv : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hT : 0 ≤ T)
   
    (hθ : 0 ≤ θ) (ht : ε*s ≤ t) (hLoss : θ*K ≤ ε/2)
    (hF : s*(2*T-Δ-E*H) ≤ F)
    (hN : numer ≤ (2*s-t)*T + s*K*H)
    (hC : count + coeffs ≤ s*K*H)
    (hD : deriv ≤ s*K*(T+H))
    (hSmall : F ≤ count + coeffs + numer + θ*deriv) :
    T ≤ (2/ε)*(Δ + (E+2*K+θ*K)*H) := by
  have h1 := mul_le_mul_of_nonneg_left hD hθ
  have h2 := mul_le_mul_of_nonneg_right ht hT
  have h3 := mul_le_mul_of_nonneg_right hLoss (mul_nonneg hs.le hT)
  have he : s*((ε/2)*T) ≤ s*(Δ + (E+2*K+θ*K)*H) := by
    nlinarith only [h1,h2,h3,hF,hN,hC,hSmall]
  have hel := (le_of_mul_le_mul_left he hs)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith only [hel]

end GonalityDensity

#print axioms GonalityDensity.weighted_numerator_chart_height_le
#print axioms GonalityDensity.weighted_height_le_of_small_frame_gap
