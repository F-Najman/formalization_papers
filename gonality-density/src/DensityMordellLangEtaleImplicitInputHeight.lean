import DensityMordellLangEtaleJetArithmetic

/-! # The heights of the fixed implicit inputs are linear in the point height -/

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues NumberField

namespace GonalityDensity

variable {F : Type*} [Field F] [NumberField F]

/-- Fixed coefficient cost for scalar evaluation. -/
noncomputable def evaluationCoefficientHeightCost {α : Type*} (P : MvPolynomial α F) : ℝ :=
  totalWeight F * Real.log (P.support.card : ℝ) +
    ∑ d ∈ P.support, Height.logHeight₁ (P.coeff d)

/-- Scalar evaluation at affine coordinates costs a fixed coefficient
term and a fixed multiple of the affine point height. -/
theorem logHeight₁_eval_le_fixed_affineHeight {α : Type*} [Finite α]
    (P : MvPolynomial α F) (x : α → F) :
    Height.logHeight₁ (eval x P) ≤ evaluationCoefficientHeightCost P +
      (P.support.card * P.totalDegree : ℕ) * logHeightAff x := by
  classical
  rw [MvPolynomial.eval_eq]
  refine (Height.logHeight₁_sum_le P.support _).trans ?_
  unfold evaluationCoefficientHeightCost
  have hmonomial (d : α →₀ ℕ) (hd : d ∈ P.support) :
      Height.logHeight₁ (P.coeff d * ∏ i ∈ d.support, x i ^ d i) ≤
        Height.logHeight₁ (P.coeff d) + (P.totalDegree : ℝ) * logHeightAff x := by
    refine (Height.logHeight₁_mul_le _ _).trans ?_
    refine add_le_add (le_refl _) ?_
    refine (Height.logHeight₁_prod_le _ _).trans ?_
    simp only [Height.logHeight₁_pow]
    calc
      _ ≤ ∑ i ∈ d.support, (d i : ℝ) * logHeightAff x := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Height.logHeight₁_le_logHeightAff x i) (Nat.cast_nonneg _)
      _ = (d.degree : ℝ) * logHeightAff x := by
        rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast MvPolynomial.le_totalDegree hd)
        (logHeightAff_nonneg _)
  have hsum := Finset.sum_le_sum hmonomial
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [add_assoc]
  refine add_le_add (le_refl _) ?_
  simpa only [Nat.cast_mul, mul_assoc] using hsum

variable {k σ A η : Type*} [Field k] [Algebra k F] [Finite σ] [Fintype η]
  [CommRing A] [Algebra k A] [Algebra (MvPolynomial σ k) A]

/-- The fixed coefficient cost of the chart relations and their
implicit derivatives. -/
noncomputable def etaleImplicitCoefficientCost
    (F : Type*) [Field F] [NumberField F] [Algebra k F]
    (P : η → MvPolynomial (Option σ) k) : ℝ :=
  (∑ j, evaluationCoefficientHeightCost ((pderiv none (P j)).map (algebraMap k F))) +
    ∑ j, ∑ m ∈ (P j).support, Height.logHeight₁ (algebraMap k F ((P j).coeff m))

/-- The fixed multiplier of the affine center height. -/
noncomputable def etaleImplicitCenterMultiplier
    (F : Type*) [Field F] [Algebra k F]
    (P : η → MvPolynomial (Option σ) k) : ℕ :=
  Nat.card (η ⊕ σ) + ∑ j,
    let Q := (pderiv none (P j)).map (algebraMap k F)
    Q.support.card * Q.totalDegree

/-- The arithmetic input tuple of a fixed chart is bounded by the affine
height of its center, with explicit coefficients depending only on the
chosen implicit relations. -/
theorem logHeightAff_etaleJetHeightInput_le_center
    (φ : A →ₐ[k] F) (y : η → A) (P : η → MvPolynomial (Option σ) k) :
    let a (j : η ⊕ σ) := j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k))
    logHeightAff (etaleJetHeightInput φ y P) ≤
      etaleImplicitCoefficientCost F P + (etaleImplicitCenterMultiplier F P : ℝ) * logHeightAff a := by
  classical
  let : Fintype σ := Fintype.ofFinite _
  intro a
  let P' (j : η) := (pderiv none (P j)).map (algebraMap k F)
  have hCoeff :
      (∑ q : Σ j : η, (P j).support, Height.logHeight₁ (algebraMap k F ((P q.1).coeff q.2))) =
      ∑ j, ∑ m ∈ (P j).support, Height.logHeight₁ (algebraMap k F ((P j).coeff m)) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_attach (P j).support
      (fun m => Height.logHeight₁ (algebraMap k F ((P j).coeff m)))
  have hVal (j : η) :
      φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k))) (pderiv none (P j))) =
        eval (a ∘ fun i : Option σ => i.elim (.inl j) Sum.inr) (P' j) := by
    unfold P'
    rw [MvPolynomial.eval_map]
    change φ.toRingHom (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k))) (pderiv none (P j))) = _
    rw [MvPolynomial.map_aeval, ← φ.comp_algebraMap, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext i
    cases i <;> rfl
  have hDeriv (j : η) :
      Height.logHeight₁ ((φ (aeval (fun i => i.elim (y j)
        (etaleCoordinate (k := k))) (pderiv none (P j))))⁻¹) ≤
      evaluationCoefficientHeightCost (P' j) +
        ((P' j).support.card * (P' j).totalDegree : ℕ) * logHeightAff a := by
    rw [Height.logHeight₁_inv, hVal]
    refine (logHeight₁_eval_le_fixed_affineHeight (P' j) _).trans ?_
    gcongr
    exact Height.logHeightAff_comp_le (fun i : Option σ => i.elim (.inl j) Sum.inr) a
  refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
  rw [Fintype.sum_sum_type]
  conv_lhs => arg 2; rw [Fintype.sum_sum_type]
  simp only [etaleJetHeightInput, Sum.elim_inl, Sum.elim_inr]
  change ((∑ i, Height.logHeight₁ (a i)) +
      ((∑ q : Σ j : η, (P j).support, Height.logHeight₁ (algebraMap k F ((P q.1).coeff q.2))) +
        ∑ j, _)) ≤ _
  rw [hCoeff]
  have hCenter : (∑ i, Height.logHeight₁ (a i)) ≤
      (Nat.card (η ⊕ σ) : ℝ) * logHeightAff a := by
    refine (Finset.sum_le_sum (fun i _ => Height.logHeight₁_le_logHeightAff a i)).trans_eq ?_
    simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hTotal := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset η)) => hDeriv j)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hTotal
  unfold etaleImplicitCoefficientCost etaleImplicitCenterMultiplier
  change _ ≤ ((∑ j, evaluationCoefficientHeightCost (P' j)) +
      ∑ j, ∑ m ∈ (P j).support, Height.logHeight₁ (algebraMap k F ((P j).coeff m))) +
      ((Nat.card (η ⊕ σ) + ∑ j, (P' j).support.card * (P' j).totalDegree : ℕ) : ℝ) *
        logHeightAff a
  rw [Nat.cast_add, Nat.cast_sum, add_mul]
  linarith only [hCenter, hTotal]

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_etaleJetHeightInput_le_center
