import DensityMordellLangOriginalChartNumerator
import DensityMordellLangActualProductHighIndex

/-! # Weighted index for an original homogeneous numerator on the actual chart product -/

open Finset MvPolynomial Height
open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace GonalityDensity

universe u

variable {k J : Type u} [Field k] [NumberField k] [Finite J] {m : ℕ}
  (A : Fin m → CommAlgCat.{u} k)
  {α γ : Fin m → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)] {n : Fin m → ℕ}
  [∀ i, Algebra (MvPolynomial (Fin (n i)) k) (A i)]
  [∀ i, IsScalarTower k (MvPolynomial (Fin (n i)) k) (A i)]
  [IsDomain (finFieldTensor k m A)]

local notation "η[" i "]" => (γ i ⊕ Fin (n i))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The projective numerator tuple can be used without identifying original
coordinates with implicit coordinates. The chart center and implicit derivative
losses enter separately. In particular a sharp projective point-height estimate
can be supplied for the center term. -/
theorem exists_nonzero_original_chart_numerator_of_frame_gap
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
    (D S : Fin m → ℕ) (hD : ∀ i j, (P i j).totalDegree ≤ D i)
    (hS : ∀ i j, (P i j).support.card ≤ S i)
    (x : ∀ i, α i → A i)
    (hx : ∀ i a, x i a = aeval (fullEtaleChartCoordinate (k := k) (σ := Fin (n i)) (y i))
      (originalProjectionAffineForm (b i) a))
    (R : Fin m → ℕ) (Q : J → MvPolynomial (Σ i, α i) k)
    (hQ : ∀ j, ∀ e ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst e i ≤ R i)
    (hNorm : ∃ q : Σ j : J, (Q j).support, (Q q.1).coeff q.2 = 1)
    (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (degree : ℕ) (hDegree : 0 < degree)
    (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (g : J → finFieldTensor k m A)
    (Hcenter Hjet : Fin m → ℝ)
    (hc : ∀ i, logHeightAff (fun j : η[i] =>
      φ i (fullEtaleChartCoordinate (k := k) (σ := Fin (n i)) (y i) j)) ≤ Hcenter i)
    (hj : ∀ i, logHeightAff (etaleJetHeightInput (φ i) (y i) (P i)) ≤ Hjet i) :
    let u j := aeval (fun v : Σ i, α i ↦ finFieldTensorInclude k m A v.1 (x v.1 v.2)) (Q j)
    let pt := finChartTensorLift m A φ
    (∀ i j, u i * g j = u j * g i) → (∃ i, u i ≠ 0) → (∃ i, pt (g i) ≠ 0) →
    (let q (z : Σ j : J, (Q j).support) := (Q z.1).coeff z.2
     let C i := logHeightAff (fun a : α i × Option (η[i]) => projectionFrameInverse (b i) a.1 a.2) +
      totalWeight k * (Fintype.card (Σ i, α i) + Fintype.card (Σ i, η[i]) + 1) * Real.log 2
     let K i := etaleJetRadiusConstant (max (D i) 1) (max (S i) 2) (Fintype.card (Fin (n i)))
     let E i := 2 * (max (D i) 1 + 2)
     totalWeight k * (((Fintype.card (Σ i, η[i]) + Fintype.card (Σ i, Fin (n i))) *
         (∑ i, R i) + ∑ i, degree * (a i)^2 : ℕ) : ℝ) * Real.log 2 +
       Height.logHeight q + (∑ i, R i * C i) + (∑ i, R i * Hcenter i) +
       t * (∑ i, (↑(degree * (a i)^2) : ℝ) *
         (totalWeight k * Real.log (K i) + E i * Hjet i)) <
       Height.logHeight (fun j ↦ pt (g j))) →
    ∃ j, u j ≠ 0 ∧ chartProductTaylor A τ (u j) ∈
      weightedJetIdeal (fun i ↦ (↑(degree * (a i.1)^2) : ℝ≥0∞)⁻¹) (ENNReal.ofReal t) := by
  classical
  intro u pt hCross hu hg hGap
  let z (i : Fin m) : η[i] → A i := fullEtaleChartCoordinate (k := k) (σ := Fin (n i)) (y i)
  let F (i : Fin m) := fullEtaleChartEquation (P i)
  let Q' (j : J) := originalChartNumerator b (Q j)
  let f (i : Fin m) := finFieldTensorInclude k m A i
  have he (j : J) : aeval (fun b : Σ i, η[i] => f b.1 (z b.1 b.2)) (Q' j) = u j := by
    rw [aeval_originalChartNumerator b z f]
    simp only [u,f,z,← hx]
  have hp := fun i => fullEtaleChartEquation_vanishes (y i) (P i) (hP i)
  have hr := fun i => fullEtaleChartEquation_derivative_nonzero (φ i) (y i) (P i) (hR i)
  have hd := fun i => fullEtaleChartEquation_degree_support (P i) (D i) (S i) (hD i) (hS i)
  obtain ⟨hQ',hHeight,_⟩ := originalChartNumerator_degree_height b Q R hQ hNorm
  have hcenter (i : Fin m) :
      logHeightAff (fun j : {j : (Σ i, η[i]) // j.1 = i} => φ j.val.1 (z j.val.1 j.val.2)) ≤
        Hcenter i := by
    let j (p : {j : (Σ i, η[i]) // j.1 = i}) : η[i] := p.property ▸ p.val.2
    have hh : (fun p : {j : (Σ i, η[i]) // j.1 = i} => φ p.val.1 (z p.val.1 p.val.2)) =
        (fun q : η[i] => φ i (z i q)) ∘ j := by
      funext p
      obtain ⟨⟨j',q⟩,hp⟩ := p
      cases hp
      rfl
    rw [hh]
    exact (logHeightAff_comp_le _ _).trans (hc i)
  have hjet (i : Fin m) :
      logHeightAff (etaleJetHeightInput (φ i) (z i) (F i)) ≤ Hjet i :=
    (logHeightAff_fullEtaleChartInput_le (φ i) (y i) (P i)).trans (hj i)
  have h :=
    exists_nonzero_chart_numerator_of_frame_gap A φ τ hτ₀ hτX z F hp hr v hv hEt
      (fun i => max (D i) 1) (fun i => max (S i) 2)
      (fun i j => (hd i j).1) (fun i j => (hd i j).2) R Q' hQ' a ha degree hDegree t ht ht₁ g
  simp only [he, f] at h
  apply h hCross hu hg
  dsimp only at hGap ⊢
  apply lt_of_le_of_lt _ hGap
  have hCsum : (∑ i, (R i : ℝ) *
      logHeightAff (fun j : {j : (Σ i, η[i]) // j.1 = i} =>
        φ j.val.1 (z j.val.1 j.val.2))) ≤ ∑ i, (R i : ℝ) * Hcenter i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcenter i) (Nat.cast_nonneg _)
  let K i := etaleJetRadiusConstant (max (D i) 1) (max (S i) 2) (Fintype.card (Fin (n i)))
  let E i : ℝ := ((2 * (max (D i) 1 + 2) : ℕ) : ℝ)
  let r i : ℝ := ((degree * (a i)^2 : ℕ) : ℝ)
  have hJsum : t * (∑ i, r i *
      (totalWeight k * Real.log (K i) + E i * logHeightAff (etaleJetHeightInput (φ i) (z i) (F i)))) ≤
      t * (∑ i, r i * (totalWeight k * Real.log (K i) + E i * Hjet i)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (hjet i) (Nat.cast_nonneg _)) _)
        (Nat.cast_nonneg _)) ht.le
  let A₀ : ℝ := totalWeight k *
    (((Fintype.card (Σ i, η[i]) + Fintype.card (Σ i, Fin (n i))) *
      (∑ i, R i) + ∑ i, degree * (a i)^2 : ℕ) : ℝ) * Real.log 2
  have hh := add_le_add (add_le_add (add_le_add_right hHeight A₀) hCsum) hJsum
  simpa only [A₀,K,E,r,add_assoc] using hh

#print axioms exists_nonzero_original_chart_numerator_of_frame_gap

end GonalityDensity
