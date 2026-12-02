import TauCeti.NumberTheory.Height.NumberField
import DensityMordellLangEtaleImplicitInputHeight
import DensityMordellLangFiniteLinearProjectionCut

/-! # Uniform height of implicit coordinate input on a selected chart -/

namespace GonalityDensity

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues

private theorem card_support_le_of_degree_cap {k ι : Type*} [Field k] [Fintype ι]
    (P : MvPolynomial ι k) (D : ℕ) (hD : P.totalDegree ≤ D) :
    P.support.card ≤ 2 ^ (Fintype.card ι * D) := by
  refine (card_support_le_two_pow P).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ ≤ ∑ _ : ι, D := Finset.sum_le_sum (fun i _ =>
      (degreeOf_le_totalDegree P i).trans hD)
    _ = _ := by simp

/-- Height of a single coefficient of a derivative of a degree-capped polynomial. -/
theorem logHeight₁_pderiv_coeff_le_uniform {k ι : Type*} [Field k] [NumberField k]
    (P : MvPolynomial ι k) (i : ι) (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hD : P.totalDegree ≤ D) (hCoeff : ∀ m, Height.logHeight₁ (P.coeff m) ≤ H)
    (m : ι →₀ ℕ) :
    Height.logHeight₁ ((pderiv i P).coeff m) ≤ H + totalWeight k * Real.log (D+1) := by
  classical
  by_cases hm : (pderiv i P).coeff m = 0
  · rw [hm, Height.logHeight₁_zero]
    exact add_nonneg hH (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ D by positivity])))
  have hc : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h
    exact hm (by simp [coeff_pderiv, h])
  have hdeg : m i + 1 ≤ D := by
    have hh := (le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr hc)).trans
      ((degreeOf_le_totalDegree _ _).trans hD)
    simpa using hh
  rw [coeff_pderiv, ← Nat.cast_succ]
  refine (Height.logHeight₁_mul_le _ _).trans (add_le_add (hCoeff _) ?_)
  rw [NumberField.logHeight₁_natCast, ← NumberField.totalWeight_eq_finrank]
  have hlog : Real.log ((m i + 1 : ℕ) : ℝ) ≤ Real.log (D + 1) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hdeg.trans (Nat.le_succ D)
  simpa using mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ totalWeight k by positivity)

/-- Logarithmic coefficient height of the actual derivative cut equation. -/
theorem logHeight_pderiv_le_uniform {k ι : Type*} [Field k] [NumberField k] [Fintype ι]
    (P : MvPolynomial ι k) (i : ι) (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hD : P.totalDegree ≤ D) (hCoeff : ∀ m, Height.logHeight₁ (P.coeff m) ≤ H) :
    (pderiv i P).logHeight ≤ (2 ^ (Fintype.card ι * D) : ℕ) *
      (H + totalWeight k * Real.log (D+1)) := by
  classical
  let Q := pderiv i P
  have hQD : Q.totalDegree ≤ D :=
    (totalDegree_pderiv_le _ _).trans ((Nat.sub_le _ _).trans hD)
  have hS := card_support_le_of_degree_cap Q D hQD
  have hz : 0 ≤ H + totalWeight k * Real.log (D+1) :=
    add_nonneg hH (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ D by positivity])))
  change Q.logHeight ≤ _
  rw [MvPolynomial.logHeight_eq_coeff Q Q.support (fun _ hm => hm)]
  refine (Height.logHeight_le_logHeightAff _).trans
    ((Height.logHeightAff_le_sum_logHeight₁ _).trans ?_)
  calc
    _ ≤ ∑ _ : Q.support, (H + totalWeight k * Real.log (D+1)) :=
      Finset.sum_le_sum (fun m _ => logHeight₁_pderiv_coeff_le_uniform P i D H hH hD hCoeff m.val)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hz

/-- Uniform arithmetic cost for actual chart relations of bounded degree whose
individual coefficients have bounded affine heights. It controls the inverse
derivatives at the point, including when those derivatives are nonzero and small. -/
theorem logHeightAff_etaleJetHeightInput_le_uniform
    {k σ η A : Type*} [Field k] [NumberField k] [Fintype σ] [Fintype η]
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial σ k) A]
    (φ : A →ₐ[k] k) (y : η → A) (P : η → MvPolynomial (Option σ) k)
    (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hD : ∀ j, (P j).totalDegree ≤ D)
    (hCoeff : ∀ j m, Height.logHeight₁ ((P j).coeff m) ≤ H) :
    let a (j : η ⊕ σ) := j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k))
    let S : ℕ := 2 ^ (Fintype.card (Option σ) * D)
    logHeightAff (etaleJetHeightInput φ y P) ≤
      (Fintype.card η : ℝ) *
        (totalWeight k * (Real.log S + S * Real.log (D+1)) + (2 * S : ℕ) * H) +
      (Fintype.card (η ⊕ σ) + Fintype.card η * S * D : ℕ) * logHeightAff a := by
  classical
  intro a S
  let Q (j : η) := pderiv none (P j)
  have hQD (j : η) : (Q j).totalDegree ≤ D :=
    (totalDegree_pderiv_le _ _).trans ((Nat.sub_le _ _).trans (hD j))
  have hPS (j : η) : (P j).support.card ≤ S := card_support_le_of_degree_cap _ _ (hD j)
  have hQS (j : η) : (Q j).support.card ≤ S := card_support_le_of_degree_cap _ _ (hQD j)
  have hMp (j : η) : ((pderiv none (P j)).map (algebraMap k k)) = Q j := by simpa only [Q, Algebra.algebraMap_self] using MvPolynomial.map_id (pderiv none (P j))
  have hQc (j : η) (m : Option σ →₀ ℕ) :
      Height.logHeight₁ ((Q j).coeff m) ≤ H + totalWeight k * Real.log (D+1) :=
    logHeight₁_pderiv_coeff_le_uniform (P j) none D H hH (hD j) (hCoeff j) m
  have hA (j : η) : evaluationCoefficientHeightCost (Q j) ≤
      totalWeight k * Real.log S + S * (H + totalWeight k * Real.log (D+1)) := by
    unfold evaluationCoefficientHeightCost
    have hs : Real.log ((Q j).support.card : ℝ) ≤ Real.log (S : ℝ) := by
      by_cases hn : (Q j).support.card = 0
      · simp only [hn, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ S by
          exact Nat.one_le_pow _ _ (by decide)))
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast hQS j)
    refine add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
    calc
      _ ≤ ∑ _ ∈ (Q j).support, (H + totalWeight k * Real.log (D+1)) :=
        Finset.sum_le_sum (fun m _ => hQc j m)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQS j) (add_nonneg hH (mul_nonneg (by positivity)
          (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ D by positivity]))))
  have hB (j : η) : (∑ m ∈ (P j).support, Height.logHeight₁ ((P j).coeff m)) ≤ S * H := by
    calc
      _ ≤ ∑ _ ∈ (P j).support, H := Finset.sum_le_sum (fun m _ => hCoeff j m)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPS j) hH
  have hC : etaleImplicitCoefficientCost k P ≤
      (Fintype.card η : ℝ) * (totalWeight k * Real.log S +
        S * (H + totalWeight k * Real.log (D+1))) + (Fintype.card η : ℝ) * (S * H) := by
    unfold etaleImplicitCoefficientCost
    simp only [Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.map_id]
    have ha := Finset.sum_le_sum (s := (univ : Finset η)) (fun j _ => hA j)
    have hb := Finset.sum_le_sum (s := (univ : Finset η)) (fun j _ => hB j)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha hb
    exact add_le_add ha hb
  have hmult : etaleImplicitCenterMultiplier k P ≤
      Fintype.card (η ⊕ σ) + Fintype.card η * S * D := by
    unfold etaleImplicitCenterMultiplier
    rw [Nat.card_eq_fintype_card]
    simp only [hMp]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : η, S * D := Finset.sum_le_sum (fun j _ =>
        Nat.mul_le_mul (hQS j) (hQD j))
      _ = _ := by simp [Nat.mul_assoc]
  refine (logHeightAff_etaleJetHeightInput_le_center φ y P).trans (add_le_add ?_ ?_)
  · refine hC.trans_eq ?_
    push_cast
    ring
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult) (logHeightAff_nonneg a)

/-- The uniform estimate in linear form for varying chart equations and points. -/
theorem exists_uniform_etaleJetHeightInput_le_linear
    {k σ η : Type*} [Field k] [NumberField k] [Fintype σ] [Fintype η]
    (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Type*} [CommRing A] [Algebra k A]
      [Algebra (MvPolynomial σ k) A]
      (φ : A →ₐ[k] k) (y : η → A) (P : η → MvPolynomial (Option σ) k) (H : ℝ),
      0 ≤ H → (∀ j, (P j).totalDegree ≤ D) →
      (∀ j m, Height.logHeight₁ ((P j).coeff m) ≤ H) →
      let a := fun j : η ⊕ σ => j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k))
      logHeightAff (etaleJetHeightInput φ y P) ≤ C * (1 + H + logHeightAff a) := by
  let S : ℕ := 2 ^ (Fintype.card (Option σ) * D)
  let a : ℝ := (Fintype.card η : ℝ) *
    (totalWeight k * (Real.log S + S * Real.log (D+1)))
  let b : ℝ := (Fintype.card η : ℝ) * (2 * S : ℕ)
  let c : ℝ := (Fintype.card (η ⊕ σ) + Fintype.card η * S * D : ℕ)
  let C := max 0 (max a (max b c))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro A _ _ _ φ y P H hH hD hCoeff x
  have ha : a ≤ C := (le_max_left a _).trans (le_max_right 0 _)
  have hb : b ≤ C := ((le_max_left b c).trans (le_max_right a _)).trans (le_max_right 0 _)
  have hc : c ≤ C := ((le_max_right b c).trans (le_max_right a _)).trans (le_max_right 0 _)
  have h := logHeightAff_etaleJetHeightInput_le_uniform φ y P D H hH hD hCoeff
  change _ ≤ (Fintype.card η : ℝ) *
    (totalWeight k * (Real.log S + S * Real.log (D+1)) + (2 * S : ℕ) * H) +
    c * logHeightAff x at h
  calc
    _ ≤ a + b * H + c * logHeightAff x := h.trans_eq (by dsimp only [a,b]; ring)
    _ ≤ C + C * H + C * logHeightAff x := add_le_add
      (add_le_add ha (mul_le_mul_of_nonneg_right hb hH))
      (mul_le_mul_of_nonneg_right hc (logHeightAff_nonneg _))
    _ = _ := by ring

#print axioms logHeight_pderiv_le_uniform
#print axioms logHeightAff_etaleJetHeightInput_le_uniform
#print axioms exists_uniform_etaleJetHeightInput_le_linear

end GonalityDensity
