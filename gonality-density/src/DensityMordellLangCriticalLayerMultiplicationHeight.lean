import DensityMordellLangCriticalLayerMultiplication
import DensityMordellLangNormalFormRowHeight

/-! # Joint affine height bounds for the Cramer polynomials -/

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues TauCeti
open scoped Nat

variable {k σ τ J I : Type*} [Field k] [NumberField k]
  [Fintype J] [DecidableEq J] [Finite I]

omit [NumberField k] [Fintype J] [DecidableEq J] in
private theorem macaulayCoefficient (P : J → MvPolynomial (σ ⊕ τ) k)
    (row shift : J → σ →₀ ℕ) (i j : J) (a : τ →₀ ℕ) :
    ((macaulayMatrix P row shift) i j).coeff a =
      if shift j ≤ row i then (P j).coeff (((row i - shift j).sumElim a)) else 0 := by
  classical
  simp only [macaulayMatrix, Matrix.of_apply, coeff_monomial_mul', one_mul]
  split_ifs
  · change ((AddMonoidAlgebra.domCongr k k Finsupp.sumFinsuppAddEquivProdFinsupp (P j)).coeff
        (row i - shift j, a)) = _
    rw [AddMonoidAlgebra.coeff_domCongr]
    rfl
  · simp

omit [NumberField k] [Fintype J] [DecidableEq J] in
private theorem macaulaySupport (P : J → MvPolynomial (σ ⊕ τ) k)
    (row shift : J → σ →₀ ℕ) (i j : J) :
    (macaulayMatrix P row shift i j).support.card ≤ (P j).support.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun a ↦ (row i - shift j).sumElim a)
  · intro a ha
    have hh := MvPolynomial.mem_support_iff.mp ha
    rw [macaulayCoefficient] at hh
    split_ifs at hh
    · exact MvPolynomial.mem_support_iff.mpr hh
    · exact (hh rfl).elim
  · intro a _ b _ hab
    exact Finsupp.ext (fun v ↦ DFunLike.congr_fun hab (.inr v))

/-- The same affine height estimate applies jointly to coefficients drawn
from arbitrarily many Macaulay determinants of a fixed size. Structural
entries equal to one, and zero entries, do not add to the input height. -/
theorem logHeightAff_macaulayDetCoefficients_le {U : Type*} [Finite U]
    (P : U → J → MvPolynomial (σ ⊕ τ) k)
    (row shift : U → J → σ →₀ ℕ) (a : U → τ →₀ ℕ)
    (x : I → k) {S : ℕ} (hS : 1 ≤ S)
    (hSupport : ∀ u j, (P u j).support.card ≤ S)
    (hCoeff : ∀ u j d, (P u j).coeff d = 0 ∨ (P u j).coeff d = 1 ∨
      ∃ i, (P u j).coeff d = x i) :
    Height.logHeightAff (fun u ↦ ((macaulayMatrix (P u) (row u) (shift u)).det).coeff (a u)) ≤
      totalWeight k * (Real.log (Fintype.card J)! + Fintype.card J * Real.log S) +
        Fintype.card J * Height.logHeightAff x := by
  classical
  let M (u : U) := macaulayMatrix (P u) (row u) (shift u)
  let d := Fintype.card J
  let B : ℝ := d ! * (S : ℝ)^d
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos d) (one_le_pow₀ hS')
  have hSupp (u : U) (i j : J) : (M u i j).support.card ≤ S :=
    (macaulaySupport (P u) (row u) (shift u) i j).trans (hSupport u j)
  have hc (v : AbsoluteValue k ℝ) (u : U) (i j : J) (t : τ →₀ ℕ) :
      v ((M u i j).coeff t) ≤ max (⨆ i, v (x i)) 1 := by
    change v ((macaulayMatrix (P u) (row u) (shift u) i j).coeff t) ≤ _
    rw [macaulayCoefficient]
    split_ifs with h
    · rcases hCoeff u j ((row u i - shift u j).sumElim t) with hz | h1 | hx
      · rw [hz,map_zero]
        exact zero_le_one.trans (le_max_right _ _)
      · rw [h1,map_one]
        exact le_max_right _ _
      · exact (coefficient_le_tupleSup v x (Or.inr hx)).trans (le_max_left _ _)
    · rw [map_zero]
      exact zero_le_one.trans (le_max_right _ _)
  apply (logHeightAff_le_of_local_affineFactor_pow x (fun u ↦ (M u).det.coeff (a u))
    B hB d ?_ ?_).trans_eq
  · rw [show B = _ from rfl, Real.log_mul
      (by exact_mod_cast (Nat.factorial_ne_zero d)) (pow_ne_zero _ (by positivity)), Real.log_pow]
  · intro v _ u
    refine (Matrix.abv_coeff_det_le (M u) (hSupp u) (hc v u) (a u)).trans_eq ?_
    simp only [nsmul_eq_mul, mul_pow, B, d, mul_assoc]
  · intro v u
    exact Matrix.abv_coeff_det_le_of_isNonarchimedean (M u)
      (isNonarchimedean _ v.property) (hc v.val u) (a u)

section Border

variable {ι : Type*} [Fintype ι] {r : ℕ}

private theorem normalized_coefficient_height_le
    (F : MvPolynomial (σ ⊕ Fin r) k) (p : σ ⊕ Fin r →₀ ℕ)
    (hp : F.coeff p ≠ 0) (t : σ ⊕ Fin r →₀ ℕ) :
    Height.logHeight₁ (F.coeff t / F.coeff p) ≤ F.logHeight := by
  by_cases ht : F.coeff t = 0
  · rw [ht,zero_div,Height.logHeight₁_zero]
    exact MvPolynomial.logHeight_nonneg _
  rw [Height.logHeight₁_div_eq_logHeight _ _, MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_support, ← Height.logHeight_eq_log_mulHeight]
  let f : Fin 2 → F.support :=
    ![⟨t,MvPolynomial.mem_support_iff.mpr ht⟩,⟨p,MvPolynomial.mem_support_iff.mpr hp⟩]
  have hf : (fun u : F.support ↦ F.coeff u.val) ∘ f = ![F.coeff t, F.coeff p] := by
    funext j
    fin_cases j <;> rfl
  rw [← hf]
  exact Height.logHeight_comp_le _ _

/-- Scalar-normalizing each cut at one nonzero coefficient bounds the affine
height of all its actual coefficients in terms of projective input heights. -/
theorem logHeightAff_normalizedCutCoefficients_le
    (F : ι → MvPolynomial (σ ⊕ Fin r) k)
    (p : ι → (σ ⊕ Fin r →₀ ℕ)) (hp : ∀ i, (F i).coeff (p i) ≠ 0)
    (S : ℕ) (hS : ∀ i, (F i).support.card ≤ S) (H : ℝ)
    (hH : 0 ≤ H) (hF : ∀ i, (F i).logHeight ≤ H) :
    Height.logHeightAff (fun u : Σ i : ι, (F i).support ↦
      (F u.1).coeff u.2.val / (F u.1).coeff (p u.1)) ≤ Fintype.card ι * S * H := by
  classical
  refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i : ι, ∑ _ : (F i).support, H := by
      exact sum_le_sum (fun i _ ↦ sum_le_sum (fun t _ ↦
        (normalized_coefficient_height_le (F i) (p i) (hp i) t.val).trans (hF i)))
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
      calc _ ≤ ∑ _ : ι, (S : ℝ) * H :=
             sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hS i) hH)
           _ = _ := by rw [sum_const,nsmul_eq_mul]; simp; ring

end Border
section CoordinateDegree

variable {ι : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] {r : ℕ}

omit [NumberField k] in
/-- In a multiplication lift, only the cut columns contribute to parameter
degrees. The Cramer replacement column is still a structural monomial. -/
theorem criticalLayer_multiplicationNumerators_degreeOf_le
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) (N : ℕ)
    (s : Finset (ι × (σ →₀ ℕ))) (row : (s ⊕ criticalLowMonomials σ N) → σ →₀ ℕ)
    (v : σ) (i j : criticalLowMonomials σ N) (t : Fin r) :
    let B := criticalLowMonomials σ N
    let P : s ⊕ B → MvPolynomial (σ ⊕ Fin r) k :=
      Sum.elim (fun a ↦ F a.val.1) (fun _ ↦ 1)
    let shift : s ⊕ B → σ →₀ ℕ := Sum.elim (fun a ↦ a.val.2) (fun b ↦ b.val)
    (macaulayMatrix (Function.update P (.inr i) (X (.inl v))) row
      (Function.update shift (.inr i) j.val)).det.degreeOf t ≤
      ∑ a : s, (F a.val.1).degreeOf (.inr t) := by
  classical
  intro B P shift
  apply (macaulay_det_degreeOf _ _ _ _).trans_eq
  rw [Fintype.sum_sum_type]
  have hi (a : B) : (Function.update P (.inr i) (X (.inl v)) (.inr a)).degreeOf (.inr t) = 0 := by
    by_cases h : a = i
    · simp [h,degreeOf_X]
    · simp [Function.update_of_ne (Sum.inr_injective.ne h),P]
  have hl (a : s) : (Function.update P (.inr i) (X (.inl v)) (.inl a)).degreeOf (.inr t) =
      (F a.val.1).degreeOf (.inr t) := by
    rw [Function.update_of_ne (by simp)]
    rfl
  simp only [hl, hi, sum_const_zero, add_zero]

end CoordinateDegree
section MultiplicationHeight

variable {ι : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] {r : ℕ}

/-- A common affine coefficient bound for the denominator and all Cramer
multiplication numerators of one selected border presentation. -/
theorem criticalLayer_multiplicationCramerHeight
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) (N : ℕ)
    (s : Finset (ι × (σ →₀ ℕ))) (row : (s ⊕ criticalLowMonomials σ N) → σ →₀ ℕ)
    (S : ℕ) (hS : 1 ≤ S) (hF : ∀ i, (F i).support.card ≤ S)
    {U : Type*} [Finite U] (a : U → (Fin r →₀ ℕ))
    (pick : U → Option (σ × criticalLowMonomials σ N × criticalLowMonomials σ N)) :
    let B := criticalLowMonomials σ N
    let P : s ⊕ B → MvPolynomial (σ ⊕ Fin r) k :=
      Sum.elim (fun t ↦ F t.val.1) (fun _ ↦ 1)
    let shift : s ⊕ B → σ →₀ ℕ := Sum.elim (fun t ↦ t.val.2) (fun j ↦ j.val)
    let D (o : Option (σ × B × B)) : MvPolynomial (Fin r) k :=
      match o with
      | none => (macaulayMatrix P row shift).det
      | some (v,i,j) =>
        (macaulayMatrix (Function.update P (.inr i) (X (.inl v))) row
          (Function.update shift (.inr i) j.val)).det
    let m := s.card + B.card
    Height.logHeightAff (fun u ↦ (D (pick u)).coeff (a u)) ≤
      totalWeight k * (Real.log m ! + m * Real.log S) +
        m * Height.logHeightAff (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val) := by
  classical
  intro B P shift D m
  let G (o : Option (σ × B × B)) : s ⊕ B → MvPolynomial (σ ⊕ Fin r) k :=
    match o with
    | none => P
    | some (v,i,_) => Function.update P (.inr i) (X (.inl v))
  let Sh (o : Option (σ × B × B)) : s ⊕ B → σ →₀ ℕ :=
    match o with
    | none => shift
    | some (_,i,j) => Function.update shift (.inr i) j.val
  have he (o : Option (σ × B × B)) : D o = (macaulayMatrix (G o) row (Sh o)).det := by
    cases o <;> rfl
  have hcase (o : Option (σ × B × B)) (j : s ⊕ B) :
      G o j = 1 ∨ (∃ v : σ, G o j = X (.inl v)) ∨ ∃ l : ι, G o j = F l := by
    cases o with
    | none =>
      cases j with
      | inl l => exact Or.inr (Or.inr ⟨l.val.1,rfl⟩)
      | inr i => exact Or.inl rfl
    | some o =>
      obtain ⟨v,i,j'⟩ := o
      by_cases hj : j = .inr i
      · subst j
        exact Or.inr (Or.inl ⟨v,Function.update_self _ _ _⟩)
      · have heq : G (some (v,i,j')) j = P j := Function.update_of_ne hj _ _
        cases j with
        | inl l => exact Or.inr (Or.inr ⟨l.val.1,heq⟩)
        | inr l => exact Or.inl heq
  simp only [he]
  have hCard : Fintype.card (s ⊕ B) = m := by simp [m]
  rw [← hCard]
  apply logHeightAff_macaulayDetCoefficients_le (fun u ↦ G (pick u))
    (fun _ ↦ row) (fun u ↦ Sh (pick u)) a _ hS
  · intro u j
    rcases hcase (pick u) j with h | ⟨v,h⟩ | ⟨l,h⟩
    · simpa [h] using hS
    · simpa [h,support_X] using hS
    · exact h ▸ hF l
  · intro u j t
    rcases hcase (pick u) j with h | ⟨v,h⟩ | ⟨l,h⟩
    · rw [h, coeff_one]
      split_ifs <;> simp
    · rw [h, coeff_X]
      split_ifs <;> simp
    · rw [h]
      by_cases hz : (F l).coeff t = 0
      · exact Or.inl hz
      · exact Or.inr (Or.inr ⟨⟨l,t,mem_support_iff.mpr hz⟩,rfl⟩)

end MultiplicationHeight
end GonalityDensity

#print axioms GonalityDensity.logHeightAff_macaulayDetCoefficients_le

#print axioms GonalityDensity.logHeightAff_normalizedCutCoefficients_le

#print axioms GonalityDensity.criticalLayer_multiplicationNumerators_degreeOf_le

#print axioms GonalityDensity.criticalLayer_multiplicationCramerHeight
