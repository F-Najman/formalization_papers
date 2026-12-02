import DensityMordellLangBlockSectionHeight
import DensityMordellLangEtaleJetRadius

/-! # Arithmetic jet estimates on products of actual étale charts -/

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues NumberField
open scoped ENNReal

namespace GonalityDensity

variable {F k κ J : Type*} [Field F] [NumberField F] [Field k] [Algebra k F]
  [Fintype κ] [Finite J] {A σ η : κ → Type*}
  [∀ i, Fintype (σ i)] [∀ i, Finite (η i)] [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra (MvPolynomial (σ i) k) (A i)]
  [∀ i, IsScalarTower k (MvPolynomial (σ i) k) (A i)]
  [∀ i, Algebra.FormallyEtale (MvPolynomial (σ i) k) (A i)]

omit [Fintype κ] [∀ i, Fintype (σ i)] [∀ i, Finite (η i)]
  [∀ i, Algebra (MvPolynomial (σ i) k) (A i)] [∀ i, IsScalarTower k (MvPolynomial (σ i) k) (A i)]
  [∀ i, Algebra.FormallyEtale (MvPolynomial (σ i) k) (A i)] [NumberField F] in
/-- The actual formal series of a coordinate function from one factor,
regarded as a series on the product chart. -/
noncomputable def blockEtaleFormalCoordinate
    (τ : ∀ i, A i →ₐ[k] MvPowerSeries (σ i) F) (y : ∀ i, η i → A i)
    (j : Σ i, η i) : MvPowerSeries (Σ i, σ i) F :=
  MvPowerSeries.rename (Function.Embedding.sigmaMk j.1) (τ j.1 (y j.1 j.2))

set_option backward.isDefEq.respectTransparency false in
/-- The height of the actual Taylor coefficients of a polynomial in functions
on a product of étale charts. Each input height is multiplied only by the
order in its own chart, independently of the section degrees. -/
theorem logHeightAff_blockEtaleSection_coefficients_le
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
    (d : (Σ i, σ i) →₀ ℕ) (C : ℕ) (hC : ∀ j, formalPolynomialJetCount (Q j) d ≤ C) :
    let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
    let a (j : Σ i, η i) := φ j.1 (y j.1 j.2)
    let K (i : κ) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
    let E (i : κ) := 2 * (D i + 2)
    logHeightAff (fun j => MvPowerSeries.coeff d (aeval (blockEtaleFormalCoordinate τ y) (Q j))) ≤
      totalWeight F * Real.log (max 1 (C : ℝ) * ∏ i, K i ^ formalBlockJetDegree i d) +
      logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // j.1 = i} => a j.val)) +
      ∑ i, (E i * formalBlockJetDegree i d : ℕ) * logHeightAff (etaleJetHeightInput (φ i) (y i) (P i)) := by
  classical
  intro c a K E
  let x (i : κ) := etaleJetHeightInput (φ i) (y i) (P i)
  let L (v : AbsoluteValue F ℝ) (i : κ) := affineLocalFactor v (x i)
  let M (v : AbsoluteValue F ℝ) (i : κ) := affineLocalFactor v
    (fun j : {j : Σ i, η i // j.1 = i} => a j.val)
  have hK i : 1 ≤ K i := one_le_etaleJetRadiusConstant _ _ _
  have hL (v) (i) : 0 ≤ L v i := zero_le_one.trans (le_max_right _ _)
  have hM (v) (i) : 0 ≤ M v i := zero_le_one.trans (le_max_right _ _)
  have hVal (v : AbsoluteValue F ℝ) (i : κ) (j : η i) : v (φ i (y i j)) ≤ M v i :=
    (le_ciSup (Finite.bddAbove_range (fun l : {j : Σ i, η i // j.1 = i} =>
      v (a l.val))) ⟨⟨i, j⟩, rfl⟩).trans (le_max_left _ _)
  have hRadius (i : κ) := abv_etaleFormalExpansion_coefficients_le_radius_pow
    (φ i) (τ i) (hτ₀ i) (hτX i) (y i) (P i) (hP i) (hR i) (D i) (S i) (hD i) (hS i)
  apply logHeightAff_blockSection_coefficients_le (blockEtaleFormalCoordinate τ y) a
    x K hK E Sigma.fst R Q hQ d C hC
  · intro v hv j e
    let B (i : κ) := K i * L v i ^ E i
    have hB i : 0 ≤ B i := mul_nonneg (zero_le_one.trans (hK i)) (pow_nonneg (hL v i) _)
    change v (MvPowerSeries.coeff e (blockEtaleFormalCoordinate τ y j)) ≤
      M v j.1 * Additive.toMul (formalBlockRadius B e)
    refine abv_coeff_formalBlock_rename_le v B hB j.1 (τ j.1 (y j.1 j.2))
      (M v j.1) (hM v j.1) (fun d => ?_) e
    by_cases hd : d = 0
    · subst d
      simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff, hτ₀, map_zero, pow_zero, mul_one]
        using hVal v j.1 j.2
    · exact ((hRadius j.1).1 v hv j.2 d hd).trans
        (le_mul_of_one_le_left (pow_nonneg (hB j.1) _) (le_max_right _ _))
  · intro v j e
    let B (i : κ) := L v.val i ^ E i
    have hB i : 0 ≤ B i := pow_nonneg (hL v.val i) _
    change v.val (MvPowerSeries.coeff e (blockEtaleFormalCoordinate τ y j)) ≤
      M v.val j.1 * Additive.toMul (formalBlockRadius B e)
    refine abv_coeff_formalBlock_rename_le v.val B hB j.1 (τ j.1 (y j.1 j.2))
      (M v.val j.1) (hM v.val j.1) (fun d => ?_) e
    by_cases hd : d = 0
    · subst d
      simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff, hτ₀, map_zero, pow_zero, mul_one]
        using hVal v.val j.1 j.2
    · exact ((hRadius j.1).2 v j.2 d hd).trans
        (le_mul_of_one_le_left (pow_nonneg (hB j.1) _) (le_max_right _ _))

omit [Field F] [NumberField F] [Algebra k F] [Finite J] [Fintype κ]
  [∀ i, Fintype (σ i)] [∀ i, Finite (η i)] [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra (MvPolynomial (σ i) k) (A i)] [∀ i, IsScalarTower k (MvPolynomial (σ i) k) (A i)]
  [∀ i, Algebra.FormallyEtale (MvPolynomial (σ i) k) (A i)] [Field k] in
theorem formalBlockJetDegree_mul_le_weight (w : κ → ℕ) (d : (Σ i, σ i) →₀ ℕ) (i : κ) :
    w i * formalBlockJetDegree i d ≤ d.weight (fun j => w j.1) := by
  classical
  simp only [formalBlockJetDegree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : j.1 = i
  · simp [h, mul_comm]
  · simp [h]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Each block's jet cap contributes only its own implicit-data penalty to
the projective height trigger on a product chart. -/
theorem mem_weightedJetIdeal_of_blockEtaleSection_frame_height_threshold_ennreal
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
    (w : (Σ i, σ i) → ℝ≥0∞) (hw : ∀ i, 0 < w i ∧ w i < ⊤)
    (t : ℝ≥0∞) (C : ℕ) (B : κ → ℕ)
    (hB : ∀ d : (Σ i, σ i) →₀ ℕ, d.weight w < t → ∀ i, formalBlockJetDegree i d ≤ B i)
    (hC : ∀ j (d : (Σ i, σ i) →₀ ℕ), d.weight w < t →
      formalPolynomialJetCount (Q j) d ≤ C)
    (f : MvPowerSeries (Σ i, σ i) F) (g : J → MvPowerSeries (Σ i, σ i) F)
    (hFrames : ∀ j, g j * f = aeval (blockEtaleFormalCoordinate τ y) (Q j))
    (hGap :
      let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
      let a (j : Σ i, η i) := φ j.1 (y j.1 j.2)
      let K (i : κ) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
      let E (i : κ) := 2 * (D i + 2)
      totalWeight F * Real.log (max 1 (C : ℝ) * ∏ i, K i ^ B i) +
        logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // j.1 = i} => a j.val)) +
        (∑ i, (E i * B i : ℕ) * logHeightAff (etaleJetHeightInput (φ i) (y i) (P i))) <
          Height.logHeight (fun j => MvPowerSeries.constantCoeff (g j))) :
    f ∈ weightedJetIdeal w t := by
  refine mem_weightedJetIdeal_of_frame_height_gap_ennreal (F := F) (σ := Σ i, σ i) (ι := J)
    w hw t f g fun d hd => ?_
  simp only [hFrames]
  have hBound := logHeightAff_blockEtaleSection_coefficients_le
    φ τ hτ₀ hτX y P hP hR D S hD hS R Q hQ d C (fun j => hC j d hd)
  refine ((logHeight_le_logHeightAff _).trans hBound).trans_lt (lt_of_le_of_lt ?_ hGap)
  have hCap := hB d hd
  let K (i : κ) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
  have hK (i : κ) : 1 ≤ K i := one_le_etaleJetRadiusConstant _ _ _
  have hprod : (∏ i, K i ^ formalBlockJetDegree i d) ≤ ∏ i, K i ^ B i :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (hK i)) _)
      (fun i _ => pow_le_pow_right₀ (hK i) (hCap i))
  have hLog :
      Real.log (max 1 (C : ℝ) * ∏ i, K i ^ formalBlockJetDegree i d) ≤
        Real.log (max 1 (C : ℝ) * ∏ i, K i ^ B i) :=
    Real.log_le_log (mul_pos (zero_lt_one.trans_le (le_max_left _ _))
        (Finset.prod_pos fun i _ => pow_pos (zero_lt_one.trans_le (hK i)) _))
      (mul_le_mul_of_nonneg_left hprod (zero_le_one.trans (le_max_left _ _)))
  refine add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLog
    (Nat.cast_nonneg _)) le_rfl) le_rfl) ?_
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_left (2 * (D i + 2)) (hCap i)) (logHeightAff_nonneg _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Each block's jet cap contributes only its own implicit-data penalty to
the projective height trigger on a product chart. -/
theorem mem_weightedJetIdeal_of_blockEtaleSection_frame_height_threshold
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
    (w : κ → ℕ) (hw : ∀ i, 0 < w i) (n C : ℕ) (B : κ → ℕ)
    (hB : ∀ i, n ≤ w i * (B i + 1))
    (hC : ∀ j (d : (Σ i, σ i) →₀ ℕ), d.weight (fun i => w i.1) < n →
      formalPolynomialJetCount (Q j) d ≤ C)
    (f : MvPowerSeries (Σ i, σ i) F) (g : J → MvPowerSeries (Σ i, σ i) F)
    (hFrames : ∀ j, g j * f = aeval (blockEtaleFormalCoordinate τ y) (Q j))
    (hGap :
      let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
      let a (j : Σ i, η i) := φ j.1 (y j.1 j.2)
      let K (i : κ) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
      let E (i : κ) := 2 * (D i + 2)
      totalWeight F * Real.log (max 1 (C : ℝ) * ∏ i, K i ^ B i) +
        logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // j.1 = i} => a j.val)) +
        (∑ i, (E i * B i : ℕ) * logHeightAff (etaleJetHeightInput (φ i) (y i) (P i))) <
          Height.logHeight (fun j => MvPowerSeries.constantCoeff (g j))) :
    f ∈ weightedJetIdeal (fun i => (w i.1 : ℝ≥0∞)) n := by
  let w' (j : Σ i, σ i) : ℝ≥0∞ := (w j.1 : ℝ≥0∞)
  have hw' (j) : 0 < w' j ∧ w' j < ⊤ :=
    ⟨by dsimp only [w']; exact_mod_cast hw j.1, ENNReal.natCast_lt_top _⟩
  have hcast (d : (Σ i, σ i) →₀ ℕ) :
      d.weight w' = (d.weight (fun i => w i.1) : ℝ≥0∞) := by
    simp [w', Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine mem_weightedJetIdeal_of_blockEtaleSection_frame_height_threshold_ennreal
    φ τ hτ₀ hτX y P hP hR D S hD hS R Q hQ w' hw' n C B ?_ ?_ f g hFrames hGap
  · intro d hd i
    rw [hcast, Nat.cast_lt] at hd
    by_contra! h
    exact (not_le_of_gt hd) ((hB i).trans ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)).trans
      (formalBlockJetDegree_mul_le_weight w d i)))
  · intro j d hd
    rw [hcast, Nat.cast_lt] at hd
    exact hC j d hd

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_blockEtaleSection_coefficients_le
#print axioms GonalityDensity.mem_weightedJetIdeal_of_blockEtaleSection_frame_height_threshold
