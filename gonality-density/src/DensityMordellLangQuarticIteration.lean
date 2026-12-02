import DensityMordellLangNormalFormRowHeight
import DensityMordellLangFiniteLinearProjectionCut

/-! # Coefficient heights of iterated homogeneous quartic maps -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ]

omit [NumberField k] in
private theorem aeval_sum_homogeneous_monomials {τ : Type*} (P : MvPolynomial σ k) (f : σ → MvPolynomial τ k) :
    MvPolynomial.aeval f P = ∑ m ∈ P.support,
      MvPolynomial.C (P.coeff m) * ∏ j : (Σ i : σ, Fin (m i)), f j.1 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply sum_congr rfl
  intro m _
  rw [aeval_monomial, Fintype.prod_sigma (fun j : (Σ i : σ, Fin (m i)) ↦ f j.1),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp

omit [NumberField k] in
private theorem occ_card_of_homogeneous {P : MvPolynomial σ k} {q : ℕ} (h : P.IsHomogeneous q)
    {m : σ →₀ ℕ} (hm : m ∈ P.support) : Fintype.card (Σ i : σ, Fin (m i)) = q := by
  classical
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [h.degree_eq_sum_deg_support hm, ← Finsupp.sum_fintype (f := m) (g := fun _ j ↦ j) (fun _ ↦ rfl)]
  rfl

omit [NumberField k] [Fintype σ] in
private theorem polynomialLength_prod_bound {α : Type*} (v : AbsoluteValue k ℝ)
    (s : Finset α) (F : α → MvPolynomial σ k) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, polynomialLength v (F i) ≤ B) :
    polynomialLength v (∏ i ∈ s, F i) ≤ B^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty,pow_zero, ← MvPolynomial.C_1, polynomialLength_C, v.map_one]
  | insert j s hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,pow_succ']
    exact (polynomialLength_mul_le _ _ _).trans (mul_le_mul (h j (mem_insert_self _ _))
      (ih (fun l hl ↦ h l (mem_insert_of_mem hl))) (polynomialLength_nonneg _ _) hB)

omit [NumberField k] in
theorem polynomialLength_substitute_le {τ : Type*} (v : AbsoluteValue k ℝ)
    {P : MvPolynomial σ k} {q : ℕ} (hq : P.IsHomogeneous q) (f : σ → MvPolynomial τ k)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ j, polynomialLength v (f j) ≤ B) :
    polynomialLength v (MvPolynomial.aeval f P) ≤ polynomialLength v P * B^q := by
  classical
  rw [aeval_sum_homogeneous_monomials, show polynomialLength v P = ∑ m ∈ P.support, v (P.coeff m) from rfl, Finset.sum_mul]
  apply (polynomialLength_sum_le v _ _).trans
  apply sum_le_sum
  intro m hm
  obtain hprod := polynomialLength_prod_bound v univ (fun j : (Σ i : σ, Fin (m i)) ↦ f j.1)
    B hB (fun j _ ↦ hf j.1)
  rw [card_univ, occ_card_of_homogeneous hq hm] at hprod
  apply (polynomialLength_mul_le _ _ _).trans
  rw [polynomialLength_C]
  exact mul_le_mul_of_nonneg_left hprod (v.nonneg _)

omit [NumberField k] in
theorem coeff_substitute_le_nonarch {τ : Type*} (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    {P : MvPolynomial σ k} {q : ℕ} (hq : P.IsHomogeneous q) (f : σ → MvPolynomial τ k)
    (U B : ℝ) (hU : 0 ≤ U) (hB : 0 ≤ B) (hP : ∀ a, v (P.coeff a) ≤ U)
    (hf : ∀ i a, v ((f i).coeff a) ≤ B) (a : τ →₀ ℕ) :
    v ((MvPolynomial.aeval f P).coeff a) ≤ U*B^q := by
  classical
  rw [aeval_sum_homogeneous_monomials,MvPolynomial.coeff_sum]
  apply abv_nonarchimedean_sum_le_const v hv _ _ (by positivity)
  intro m hm
  rw [MvPolynomial.coeff_C_mul,map_mul]
  have hprod := MvPolynomial.abv_coeff_prod_le_of_isNonarchimedean
    (v := v) (s := univ) (fun j : (Σ i : σ, Fin (m i)) ↦ f j.1) hv (fun j _ ↦ hf j.1) a
  rw [prod_const,card_univ,occ_card_of_homogeneous hq hm] at hprod
  exact mul_le_mul (hP m) hprod (v.nonneg _) hU

/-- Coordinate polynomials obtained by iterating a fixed presentation. -/
noncomputable def iterateCoordinateForms (F : σ → MvPolynomial σ k) : ℕ → σ → MvPolynomial σ k
  | 0 => X
  | n+1 => fun i ↦ MvPolynomial.aeval (iterateCoordinateForms F n) (F i)

omit [NumberField k] [Fintype σ] in
theorem iterateCoordinateForms_homogeneous (F : σ → MvPolynomial σ k) (q : ℕ)
    (hF : ∀ j, (F j).IsHomogeneous q) (n : ℕ) (i : σ) :
    (iterateCoordinateForms F n i).IsHomogeneous (q^n) := by
  induction n generalizing i with
  | zero => simpa [iterateCoordinateForms] using isHomogeneous_X k i
  | succ n ih =>
    simpa [iterateCoordinateForms,pow_succ,mul_comm] using (hF i).aeval _ ih

omit [NumberField k] in
/-- Uniform local majorants for iterated quartic coordinates, in polynomial
length at infinite places and coefficient sup-norm at finite places. -/
theorem iterateCoordinateForms_localBounds (v : AbsoluteValue k ℝ)
    (F : σ → MvPolynomial σ k) (hF : ∀ i, (F i).IsHomogeneous 4)
    (S : ℕ) (hs : 1 ≤ (S : ℝ)) (hS : ∀ j, (F j).support.card ≤ S)
    (Xv : ℝ) (hX : 1 ≤ Xv) (hx : ∀ j a, v ((F j).coeff a) ≤ Xv) (n : ℕ) (j : σ) :
    polynomialLength v (iterateCoordinateForms F n j) ≤ (S*Xv)^(4^n : ℕ) ∧
      (IsNonarchimedean v → ∀ a, v ((iterateCoordinateForms F n j).coeff a) ≤ Xv^(4^n : ℕ)) := by
  classical
  let e (n : ℕ) := ∑ t ∈ range n, 4^t
  have hstep (n : ℕ) : e (n+1) = 1+4*e n := by
    simp [e, sum_range_succ',pow_succ',Finset.mul_sum,add_comm]
  have hpow (n : ℕ) : e n < 4^n := by
    induction n with
    | zero => simp [e]
    | succ n ih => rw [hstep,pow_succ']; omega
  have harch (n : ℕ) (j : σ) :
      polynomialLength v (iterateCoordinateForms F n j) ≤ ((S:ℝ)*Xv)^(e n) := by
    induction n generalizing j with
    | zero => simp [iterateCoordinateForms,e,MvPolynomial.X]
    | succ n ih =>
      have hlen : polynomialLength v (F j) ≤ S*Xv := by
        unfold polynomialLength
        apply (sum_le_sum (s := (F j).support) (fun a _ ↦ hx j a)).trans
        simp only [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (hX))
        exact_mod_cast hS j
      apply (polynomialLength_substitute_le v (hF j) _ _ (by have := hX; positivity) ih).trans
      rw [hstep,pow_add,pow_one,pow_mul']
      gcongr
  have hfin (hv : IsNonarchimedean v) (n : ℕ) (j : σ) (a : σ →₀ ℕ) :
      v ((iterateCoordinateForms F n j).coeff a) ≤ (Xv)^(e n) := by
    induction n generalizing j a with
    | zero =>
      simp only [iterateCoordinateForms,e,range_zero,sum_empty,pow_zero,MvPolynomial.coeff_X]
      split_ifs <;> simp
    | succ n ih =>
      apply (coeff_substitute_le_nonarch v hv (hF j) _ _ _ (zero_le_one.trans (hX))
        (pow_nonneg (zero_le_one.trans (hX)) _) (hx j) ih a).trans
      rw [hstep,pow_add,pow_one,pow_mul']
  exact ⟨(harch n j).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hs hX) (hpow n).le),
    fun hv a ↦ (hfin hv n j a).trans (pow_le_pow_right₀ hX (hpow n).le)⟩

/-- Every tuple of coefficients of the k-fold iterate of a homogeneous
quartic presentation has logarithmic height at most a fixed constant
times 4^k. In particular, this is quadratic in the multiplier 2^k. -/
theorem exists_iterated_quartic_coefficient_height_bound
    (F : σ → MvPolynomial σ k) (hF : ∀ i, (F i).IsHomogeneous 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ {J : Type*} [Finite J] (i : J → σ) (a : J → σ →₀ ℕ),
      Height.logHeightAff (fun j ↦ (iterateCoordinateForms F n (i j)).coeff (a j)) ≤ (4:ℝ)^n*B := by
  classical
  let I := Σ l : σ, (F l).support
  let x (u : I) := (F u.1).coeff u.2.val
  let S := max 1 (univ.sup (fun i ↦ (F i).support.card))
  have hs : (1:ℝ) ≤ S := by dsimp [S]; exact_mod_cast le_max_left 1 _
  let Xv (v : AbsoluteValue k ℝ) := max (⨆ i, v (x i)) 1
  have hX (v) : 1 ≤ Xv v := le_max_right _ _
  have hx (v : AbsoluteValue k ℝ) (l a) : v ((F l).coeff a) ≤ Xv v := by
    apply (coefficient_le_tupleSup v x _).trans (le_max_left _ _)
    by_cases hz : (F l).coeff a = 0
    · exact Or.inl hz
    · exact Or.inr ⟨⟨l,a,mem_support_iff.mpr hz⟩,rfl⟩
  let B := (totalWeight k : ℝ)*Real.log S + Height.logHeightAff x
  have hb : 0 ≤ B := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hs)) (logHeightAff_nonneg _)
  have hlocal (v : AbsoluteValue k ℝ) := iterateCoordinateForms_localBounds v F hF S hs
    (fun j ↦ (le_sup (f := fun i ↦ (F i).support.card) (mem_univ j)).trans (le_max_right 1 _))
    (Xv v) (hX v) (hx v)
  refine ⟨B,hb,fun n J _ i a ↦ ?_⟩
  have hh := logHeightAff_le_of_local_affineFactor_pow x
    (fun j ↦ (iterateCoordinateForms F n (i j)).coeff (a j))
    ((S:ℝ)^(4^n : ℕ)) (one_le_pow₀ hs) (4^n : ℕ) (fun v _ j ↦ ?_) (fun v j ↦ (hlocal v n (i j)).2 (isNonarchimedean _ v.property) (a j))
  · apply hh.trans_eq
    rw [Real.log_pow]
    push_cast
    dsimp [B]
    ring
  · rw [← mul_pow]
    refine le_trans ?_ ((hlocal v n (i j)).1)
    let P := iterateCoordinateForms F n (i j)
    by_cases hz : P.coeff (a j) = 0
    · simp [show (iterateCoordinateForms F n (i j)).coeff (a j) = 0 from hz,polynomialLength_nonneg]
    · exact single_le_sum (s := P.support) (f := fun m ↦ v (P.coeff m))
        (fun m _ ↦ v.nonneg _) (mem_support_iff.mpr hz)

end GonalityDensity

#print axioms GonalityDensity.iterateCoordinateForms_homogeneous
#print axioms GonalityDensity.exists_iterated_quartic_coefficient_height_bound
