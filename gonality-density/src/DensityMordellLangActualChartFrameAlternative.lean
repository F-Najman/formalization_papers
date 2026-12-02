import DensityMordellLangOriginalChartNumerator
import DensityMordellLangOriginalNumeratorHighIndex
import DensityMordellLangConcreteSmallFrameGap

/-! # Weighted index for an original homogeneous numerator on the actual chart product -/

open Finset MvPolynomial Height
open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace GonalityDensity

universe u

variable {k J : Type u} [Field k] [NumberField k] [Finite J] {e : ℕ}
  (A : Fin (e+1) → CommAlgCat.{u} k)
  {α γ : Fin (e+1) → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)] {n : Fin (e+1) → ℕ}
  [∀ i, Algebra (MvPolynomial (Fin (n i)) k) (A i)]
  [∀ i, IsScalarTower k (MvPolynomial (Fin (n i)) k) (A i)]
  [IsDomain (finFieldTensor k (e+1) A)]

local notation "η[" i "]" => (γ i ⊕ Fin (n i))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The actual original-coordinate numerator has high index, or one
weighted point height is bounded by the difference and the cut budget. -/
theorem actual_chart_frame_alternative
    (he : 0 < e)
    (b : ∀ i, Module.Basis (Option (η[i])) k (α i → k))
    (φ : ∀ i, A i →ₐ[k] k) (τ : ∀ i, A i →ₐ[k] MvPowerSeries (Fin (n i)) k)
    (hτ₀ : ∀ i a, MvPowerSeries.constantCoeff (τ i a) = φ i a)
    (hτX : ∀ i (j : Fin (n i)), τ i (etaleCoordinate (k := k) j) =
      MvPowerSeries.C (φ i (etaleCoordinate (k := k) j)) + MvPowerSeries.X j)
    (y : ∀ i, γ i → A i) (P : ∀ i, γ i → MvPolynomial (Option (Fin (n i))) k)
    (hP : ∀ i j, aeval (fun l ↦ l.elim (y i j) (etaleCoordinate (k := k))) (P i j) = 0)
    (hR : ∀ i j, φ i (aeval (fun l ↦ l.elim (y i j) (etaleCoordinate (k := k)))
      (pderiv none (P i j))) ≠ 0)
    (v : ∀ i, A i) (hv : ∀ i, φ i (v i) ≠ 0)
    (hEt : ∀ i, Algebra.FormallyEtale (MvPolynomial (Fin (n i)) k) (Localization.Away (v i)))
    (D S : Fin (e+1) → ℕ) (hD : ∀ i j, (P i j).totalDegree ≤ D i)
    (hS : ∀ i j, (P i j).support.card ≤ S i)
    (x : ∀ i, α i → A i)
    (hx : ∀ i a, x i a = aeval (fullEtaleChartCoordinate (k := k) (σ := Fin (n i)) (y i))
      (originalProjectionAffineForm (b i) a))
    (a : Fin (e+1) → ℕ) (ha : ∀ i, 0 < a i)
    (s δ degree : ℕ) (hs : 0 < s) (hδ : δ ≤ 2*s)
    (hDegree : 0 < degree) (hd : degree ≤ s)
    (θ ε : ℝ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hε : 0 < ε) (hδ' : ε*s ≤ δ)
    (Q : J → MvPolynomial (Σ i, α i) k)
    (hQ : ∀ j, ∀ e' ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst e' i ≤
      weightedAuxiliaryMultidegree a s δ i)
    (hNorm : ∃ q : Σ j : J, (Q j).support, (Q q.1).coeff q.2 = 1)
    (g : J → finFieldTensor k (e+1) A)
    (h cost : Fin (e+1) → ℝ) (hh : ∀ i, 0 ≤ h i) (hcost : ∀ i, 1 ≤ cost i)
    (L V U J₁ E₁ C W Δ : ℝ) (hL : 0 ≤ L) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hJ₁ : 0 ≤ J₁) (hE₁ : 0 ≤ E₁) (hC : 0 ≤ C)
    (hc : ∀ i, logHeightAff (fun j : η[i] =>
      φ i (fullEtaleChartCoordinate (k := k) (σ := Fin (n i)) (y i) j)) ≤ h i + U)
    (hj : ∀ i, logHeightAff (etaleJetHeightInput (φ i) (y i) (P i)) ≤ C*(h i + cost i)) :
    let u j := aeval (fun q : Σ i, α i ↦ finFieldTensorInclude k (e+1) A q.1 (x q.1 q.2)) (Q j)
    let pt := finChartTensorLift (e+1) A φ
    let H := ∑ i, (a i : ℝ)^2 * cost i
    let T := ∑ i : Fin e, ((a i.castSucc : ℝ)^2*h i.castSucc + (a i.succ : ℝ)^2*h i.succ)
    let N := Fintype.card (Σ i, η[i]) + Fintype.card (Σ i, Fin (n i))
    let M : ℝ := 5 * (totalWeight k * (N+1) * Real.log 2)
    let K := concreteChartUniformLoss M L V U J₁ E₁ C
    let q (j : Σ j : J, (Q j).support) := (Q j.1).coeff j.2
    let V' i := logHeightAff (fun p : α i × Option (η[i]) => projectionFrameInverse (b i) p.1 p.2) +
      totalWeight k * (Fintype.card (Σ i, α i) + Fintype.card (Σ i, η[i]) + 1) * Real.log 2
    let J' i := totalWeight k *
      Real.log (etaleJetRadiusConstant (max (D i) 1) (max (S i) 2) (Fintype.card (Fin (n i))))
    let E' i : ℝ := ((2 * (max (D i) 1 + 2) : ℕ) : ℝ)
    θ*K ≤ ε/2 →
    (∀ i, V' i ≤ V) → (∀ i, J' i ≤ J₁) → (∀ i, E' i ≤ E₁) →
    Height.logHeight q ≤ (s:ℝ)*L*H →
    (s:ℝ)*(2*T-Δ-W*H) ≤ Height.logHeight (fun j ↦ pt (g j)) →
    (∀ i j, u i * g j = u j * g i) → (∃ i, u i ≠ 0) → (∃ i, pt (g i) ≠ 0) →
    (∃ i, (a i : ℝ)^2 * h i ≤ (2/ε)*Δ + ((2/ε)*(W+2*K+ε/2))*H) ∨
    (∃ j, u j ≠ 0 ∧ chartProductTaylor A τ (u j) ∈
      weightedJetIdeal (fun i ↦ (↑(degree * (a i.1)^2) : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ)) := by
  classical
  intro u pt H T N M K q V' J' E' hθ' hV' hJ' hE' hCoeff hFrame hCross hu hg
  let R := weightedAuxiliaryMultidegree a s δ
  let F := Height.logHeight (fun j ↦ pt (g j))
  let C₀ := totalWeight k * ((N * (∑ i, R i) + ∑ i, degree * (a i)^2 : ℕ) : ℝ) * Real.log 2
  let C₁ := (M/5)*(∑ i : Fin (e+1), ((R i : ℝ)+(degree : ℝ)*(a i : ℝ)^2))
  let rest := Height.logHeight q + (∑ i, R i * V' i) + (∑ i, R i * (h i + U)) +
    θ * (∑ i, (↑(degree * (a i)^2) : ℝ) * (J' i + E' i * (C*(h i+cost i))))
  by_cases hGap : C₀ + rest < F
  · right
    apply exists_nonzero_original_chart_numerator_of_frame_gap A b φ τ hτ₀ hτX y P hP hR v hv
      hEt D S hD hS x hx R Q hQ hNorm a ha degree hDegree θ hθ hθ₁ g
      (fun i => h i+U) (fun i => C*(h i+cost i)) hc hj hCross hu hg
    simpa only [C₀,rest,F,pt,N,q,V',J',E',Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,add_assoc]
      using hGap
  · left
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hC₀ : C₀ ≤ C₁ := by
      have hA : (N : ℝ) * (∑ i, (R i : ℝ)) +
          (∑ i, (degree : ℝ)*(a i : ℝ)^2) ≤
          ((N : ℝ)+1)*((∑ i, (R i : ℝ))+(∑ i, (degree : ℝ)*(a i : ℝ)^2)) := by
        have hR₀ : 0 ≤ (∑ i, (R i : ℝ)) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hD₀ : 0 ≤ (N : ℝ)*(∑ i, (degree : ℝ)*(a i : ℝ)^2) := by positivity
        nlinarith only [hR₀,hD₀]
      have hA' := mul_le_mul_of_nonneg_right hA
        (mul_nonneg (Nat.cast_nonneg (totalWeight k)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
      dsimp only [C₀,C₁,M]
      push_cast
      rw [Finset.sum_add_distrib]
      convert hA' using 1 <;> ring
    have hSmall : F ≤ C₁ + rest := (le_of_not_gt hGap).trans (add_le_add_left hC₀ rest)
    obtain ⟨i,hi⟩ := exists_coordinate_le_of_concrete_small_frame_gap he a s δ degree hs
      hδ hd h cost (fun i => h i+U) V' J' E' (fun i => C*(h i+cost i)) hh hcost
      (fun i => mul_nonneg hC (add_nonneg (hh i) (zero_le_one.trans (hcost i))))
      M L V U J₁ E₁ C W ε θ F Δ (Height.logHeight q) hM hL hV hU hJ₁ hE₁ hC hε hθ.le
      hθ' hδ' (fun _ => le_rfl) hV' hJ' hE' (fun _ => le_rfl)
      hFrame hCoeff (by simpa only [C₁,rest,R,add_assoc] using hSmall)
    have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (zero_le_one.trans (hcost i))
    refine ⟨i,hi.trans ?_⟩
    gcongr

#print axioms actual_chart_frame_alternative

end GonalityDensity
