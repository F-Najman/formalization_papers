import DensityMordellLangBlockEtaleSectionJets

/-! # The reciprocal-weight jet trigger for Vojta block cuts -/

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues NumberField
open scoped ENNReal

namespace GonalityDensity

variable {F k κ J : Type*} [Field F] [NumberField F] [Field k] [Algebra k F]
  [Fintype κ] [Finite J] {A σ η : κ → Type*}
  [∀ i, Fintype (σ i)] [∀ i, Finite (η i)] [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra (MvPolynomial (σ i) k) (A i)]
  [∀ i, IsScalarTower k (MvPolynomial (σ i) k) (A i)]
  [∀ i, Algebra.FormallyEtale (MvPolynomial (σ i) k) (A i)]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The arithmetic frame-height trigger for the reciprocal squared Vojta
weights. The derivative loss is linear in the target weighted index. -/
theorem mem_weightedJetIdeal_of_vojtaReciprocal_frame_height_threshold
    (φ : ∀ i, A i →ₐ[k] F) (τ : ∀ i, A i →ₐ[k] MvPowerSeries (σ i) F)
    (hτ₀ : ∀ i a, MvPowerSeries.constantCoeff (τ i a) = φ i a)
    (hτX : ∀ (i : κ) (j : σ i), τ i (etaleCoordinate (k := k) j) =
      MvPowerSeries.C (φ i (etaleCoordinate (k := k) j)) + MvPowerSeries.X j)
    (y : ∀ i, η i → A i) (P : ∀ i, η i → MvPolynomial (Option (σ i)) k)
    (hP : ∀ i j, aeval (fun l => l.elim (y i j) (etaleCoordinate (k := k))) (P i j) = 0)
    (hR : ∀ i j, φ i (aeval (fun l => l.elim (y i j) (etaleCoordinate (k := k)))
      (pderiv none (P i j))) ≠ 0)
    (D S : κ → ℕ) (hD : ∀ i j, (P i j).totalDegree ≤ D i)
    (hS : ∀ i j, (P i j).support.card ≤ S i)
    (R : κ → ℕ) (Q : J → MvPolynomial (Σ i, η i) F)
    (hQ : ∀ j, ∀ m ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst m i ≤ R i)
    (a : κ → ℕ) (ha : ∀ i, 0 < a i) (degree : ℕ) (hDegree : 0 < degree)
    (t : ℝ) (ht : 0 < t) (C : ℕ)
    (hC : ∀ j (d : (Σ i, σ i) →₀ ℕ),
      d.weight (fun i => (↑(degree * (a i.1)^2) : ℝ≥0∞)⁻¹) < ENNReal.ofReal t →
      formalPolynomialJetCount (Q j) d ≤ C)
    (f : MvPowerSeries (Σ i, σ i) F) (g : J → MvPowerSeries (Σ i, σ i) F)
    (hFrames : ∀ j, g j * f = aeval (blockEtaleFormalCoordinate τ y) (Q j))
    (hGap :
      let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
      let x (j : Σ i, η i) := φ j.1 (y j.1 j.2)
      let K (i : κ) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
      let E (i : κ) := 2 * (D i + 2)
      totalWeight F * Real.log (max 1 (C : ℝ)) +
        logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // j.1 = i} => x j.val)) +
        t * (∑ i, (↑(degree * (a i)^2) : ℝ) *
          (totalWeight F * Real.log (K i) + E i * logHeightAff (etaleJetHeightInput (φ i) (y i) (P i)))) <
          Height.logHeight (fun j => MvPowerSeries.constantCoeff (g j))) :
    f ∈ weightedJetIdeal (fun i => (↑(degree * (a i.1)^2) : ℝ≥0∞)⁻¹) (ENNReal.ofReal t) := by
  classical
  let r (i : κ) := degree * (a i)^2
  have hr (i : κ) : 0 < r i := Nat.mul_pos hDegree (pow_pos (ha i) _)
  let w (i : Σ i, σ i) := (r i.1 : ℝ≥0∞)⁻¹
  have hW (i : Σ i, σ i) : 0 < w i ∧ w i < ⊤ := by
    change 0 < (r i.1 : ℝ≥0∞)⁻¹ ∧ (r i.1 : ℝ≥0∞)⁻¹ < ⊤
    exact ⟨ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
      ENNReal.inv_lt_top.mpr (by exact_mod_cast hr i.1)⟩
  let B (i : κ) := ⌈t * (r i : ℝ)⌉₊ - 1
  have hCap (d : (Σ i, σ i) →₀ ℕ) (hd : d.weight w < ENNReal.ofReal t) (i : κ) :
      formalBlockJetDegree i d ≤ B i :=
    formalBlockJetDegree_le_pred_ceil_of_reciprocal r hr t d hd i
  have hB (i : κ) : (B i : ℝ) ≤ t * (r i : ℝ) := by
    have hr' : 0 < (r i : ℝ) := by exact_mod_cast hr i
    have hpos := mul_pos ht hr'
    change ((⌈t * (r i : ℝ)⌉₊ - 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr hpos), Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hpos.le]
  refine mem_weightedJetIdeal_of_blockEtaleSection_frame_height_threshold_ennreal
    φ τ hτ₀ hτX y P hP hR D S hD hS R Q hQ w hW (ENNReal.ofReal t) C B
    hCap hC f g hFrames ?_
  let K (i : κ) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
  let E (i : κ) := 2 * (D i + 2)
  let H (i : κ) := logHeightAff (etaleJetHeightInput (φ i) (y i) (P i))
  let N := (totalWeight F : ℝ)
  have hK (i : κ) : 1 ≤ K i := one_le_etaleJetRadiusConstant _ _ _
  have hK₀ (i : κ) : 0 < K i := zero_lt_one.trans_le (hK i)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hLog :
      N * Real.log (max 1 (C : ℝ) * ∏ i, K i ^ B i) =
        N * Real.log (max 1 (C : ℝ)) + ∑ i, (B i : ℝ) * (N * Real.log (K i)) := by
    rw [Real.log_mul (zero_lt_one.trans_le (le_max_left _ _)).ne'
      (Finset.prod_pos fun i _ => pow_pos (hK₀ i) _).ne',
      Real.log_prod (fun i _ => (pow_pos (hK₀ i) _).ne'), mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Real.log_pow]; ring
  have hSum :
      (∑ i, (B i : ℝ) * (N * Real.log (K i))) +
          (∑ i, (↑(E i * B i) : ℝ) * H i) =
      ∑ i, (B i : ℝ) * (N * Real.log (K i) + E i * H i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul]; ring
  have hLoss :
      (∑ i, (B i : ℝ) * (N * Real.log (K i) + E i * H i)) ≤
        t * ∑ i, (r i : ℝ) * (N * Real.log (K i) + E i * H i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB i)
      (add_nonneg (mul_nonneg hN (Real.log_nonneg (hK i)))
        (mul_nonneg (Nat.cast_nonneg _) (logHeightAff_nonneg _)))
  dsimp only at hGap ⊢
  let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
  let x (j : Σ i, η i) := φ j.1 (y j.1 j.2)
  let A₀ := logHeightAff c
  let B₀ := ∑ i, R i * logHeightAff (fun j : {j // j.1 = i} => x j.val)
  change N * Real.log (max 1 (C : ℝ) * ∏ i, K i ^ B i) + A₀ + B₀ +
      (∑ i, (↑(E i * B i) : ℝ) * H i) < _ 
  change N * Real.log (max 1 (C : ℝ)) + A₀ + B₀ +
      t * (∑ i, (r i : ℝ) * (N * Real.log (K i) + E i * H i)) < _ at hGap
  rw [hLog]
  calc
    _ = N * Real.log (max 1 (C : ℝ)) + A₀ + B₀ +
      ((∑ i, (B i : ℝ) * (N * Real.log (K i))) +
       (∑ i, (↑(E i * B i) : ℝ) * H i)) := by ring
    _ < _ := by
      rw [hSum]
      exact lt_of_le_of_lt (by gcongr) hGap

end GonalityDensity

#print axioms GonalityDensity.mem_weightedJetIdeal_of_vojtaReciprocal_frame_height_threshold
