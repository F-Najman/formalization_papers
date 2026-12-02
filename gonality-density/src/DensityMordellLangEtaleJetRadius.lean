import DensityMordellLangEtaleJetArithmetic

/-! # A fixed derivative radius for an étale coordinate family -/

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues NumberField

namespace GonalityDensity

/-- A common archimedean radius constant for the entire fixed chart. -/
noncomputable def etaleJetRadiusConstant (D S N : ℕ) : ℝ :=
  max 1 (D : ℝ) * (8 * (max 1 (D : ℝ)) ^ 3) * max 1 (N : ℝ) * (max 1 (S : ℝ)) ^ 2

theorem one_le_etaleJetRadiusConstant (D S N : ℕ) : 1 ≤ etaleJetRadiusConstant D S N := by
  unfold etaleJetRadiusConstant
  have ha : 1 ≤ max 1 (D : ℝ) := le_max_left _ _
  have hb : 1 ≤ 8 * (max 1 (D : ℝ)) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) (le_max_left _ _))
    (one_le_pow₀ (le_max_left _ _))

private theorem etaleJetCoefficientConstant_le_pow (D S N q : ℕ) (hq : 0 < q) :
    max 1 ((D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (q - 1) * (N : ℝ) ^ q *
      (S : ℝ) ^ (2 * q - 1)) ≤ etaleJetRadiusConstant D S N ^ q := by
  apply max_le (one_le_pow₀ (one_le_etaleJetRadiusConstant D S N))
  let a := max 1 (D : ℝ)
  let b := 8 * a ^ 3
  let c := max 1 (N : ℝ)
  let e := max 1 (S : ℝ)
  have hD₁ : 1 ≤ a := le_max_left _ _
  have hS₁ : 1 ≤ e := le_max_left _ _
  have hB₁ : 1 ≤ b := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD₁)
  have hA : (D : ℝ) ≤ a ^ q := (le_max_right _ _).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hD₁ (show 1 ≤ q from hq))
  have hB : (8 * (D : ℝ) ^ 3) ^ (q - 1) ≤ b ^ q := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (pow_le_pow_right₀ hB₁ (by omega))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _) (by norm_num)
  have hC : (N : ℝ) ^ q ≤ c ^ q :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _
  have hE : (S : ℝ) ^ (2 * q - 1) ≤ (e ^ 2) ^ q := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hS₁ (by omega))
  change _ ≤ (a * b * c * e ^ 2) ^ q
  rw [mul_pow (a * b * c), mul_pow (a * b), mul_pow a]
  gcongr

variable {F k σ A η : Type*} [Field F] [NumberField F] [Field k] [Algebra k F]
  [Fintype σ] [Finite η] [CommRing A] [Algebra k A] [Algebra (MvPolynomial σ k) A]
  [IsScalarTower k (MvPolynomial σ k) A] [Algebra.FormallyEtale (MvPolynomial σ k) A]

set_option backward.isDefEq.respectTransparency false in
/-- For nonconstant coefficients, one common local radius raised to the
Taylor order works for every function in the fixed family. -/
theorem abv_etaleFormalExpansion_coefficients_le_radius_pow
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (y : η → A) (P : η → MvPolynomial (Option σ) k)
    (hP : ∀ j, aeval (fun i => i.elim (y j) (etaleCoordinate (k := k))) (P j) = 0)
    (hR : ∀ j, φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k)))
      (pderiv none (P j))) ≠ 0)
    (D S : ℕ) (hD : ∀ j, (P j).totalDegree ≤ D) (hS : ∀ j, (P j).support.card ≤ S) :
    let L (v : AbsoluteValue F ℝ) := max (⨆ i, v (etaleJetHeightInput φ y P i)) 1
    let B := etaleJetRadiusConstant D S (Fintype.card σ)
    (∀ v ∈ archAbsVal (K := F), ∀ j (d : σ →₀ ℕ), d ≠ 0 →
      v (MvPowerSeries.coeff d (τ (y j))) ≤ (B * L v ^ (2 * (D + 2))) ^ d.degree) ∧
    (∀ v : nonarchAbsVal (K := F), ∀ j (d : σ →₀ ℕ), d ≠ 0 →
      v.val (MvPowerSeries.coeff d (τ (y j))) ≤ (L v.val ^ (2 * (D + 2))) ^ d.degree) := by
  intro L B
  have hL (v) : 1 ≤ L v := le_max_right _ _
  have hExp (d : σ →₀ ℕ) : (2 * d.degree - 1) * (D + 2) ≤ (2 * (D + 2)) * d.degree := by
    rw [mul_comm 2 (D + 2), mul_assoc]
    simpa only [mul_comm (D + 2), ← mul_assoc, mul_comm 2 d.degree] using
      Nat.mul_le_mul_right (D + 2) (Nat.sub_le (2 * d.degree) 1)
  constructor
  · intro v hv j d hd
    have h := (abv_etaleFormalExpansion_coefficients_le φ τ hτ₀ hτX y P hP hR D S hD hS d hd).1 v hv j
    rw [mul_pow, ← pow_mul]
    refine h.trans (mul_le_mul ?_ (pow_le_pow_right₀ (hL v) (hExp d)) ?_ ?_)
    · exact etaleJetCoefficientConstant_le_pow D S (Fintype.card σ) _ (Nat.pos_of_ne_zero
        ((Finsupp.degree_eq_zero_iff d).not.mpr hd))
    · exact pow_nonneg (zero_le_one.trans (hL v)) _
    · exact pow_nonneg (zero_le_one.trans (one_le_etaleJetRadiusConstant D S _)) _
  · intro v j d hd
    have h := (abv_etaleFormalExpansion_coefficients_le φ τ hτ₀ hτX y P hP hR D S hD hS d hd).2 v j
    exact h.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (hL v.val) (hExp d))

end GonalityDensity

#print axioms GonalityDensity.abv_etaleFormalExpansion_coefficients_le_radius_pow
