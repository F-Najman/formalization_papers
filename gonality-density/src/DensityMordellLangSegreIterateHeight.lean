import DensityMordellLangSegreFormSubstitution

/-! # Joint coefficient heights for Segre forms evaluated on two quartic iterates -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

variable {k α β δ μ : Type*} [Field k] [NumberField k]
  [Fintype α] [Fintype β] [Fintype δ] [Fintype μ]

omit [NumberField k] [Fintype δ] in
private theorem abv_coeff_le_length (v : AbsoluteValue k ℝ) (P : MvPolynomial δ k) (a : δ →₀ ℕ) :
    v (P.coeff a) ≤ polynomialLength v P := by
  by_cases hz : P.coeff a = 0
  · simpa [hz] using polynomialLength_nonneg v P
  exact single_le_sum (s := P.support) (f := fun m ↦ v (P.coeff m)) (fun _ _ ↦ v.nonneg _)
    (mem_support_iff.mpr hz)

/-- For a fixed finite system of degree-q Segre forms and a fixed
quartic map, the height of any joint coefficient tuple after separately
iterating r times and s times is O(4^r+4^s). -/
theorem exists_height_bound_segre_quartic_iterates
    (F : δ → MvPolynomial δ k) (hF : ∀ i, (F i).IsHomogeneous 4)
    {q : ℕ} (P : μ → MvPolynomial (α × β) k) (hP : ∀ i, (P i).IsHomogeneous q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r s : ℕ, ∀ {J : Type*} [Finite J] (i : J → μ)
      (l : J → α → δ) (b : J → β → δ) (a : J → (δ ⊕ δ) →₀ ℕ),
      Height.logHeightAff (fun j ↦ (segreFormSubstitution (P (i j))
        (fun z ↦ iterateCoordinateForms F r (l j z))
        (fun z ↦ iterateCoordinateForms F s (b j z))).coeff (a j)) ≤ B*((4:ℝ)^r+4^s) := by
  classical
  let I := (Σ i : δ, (F i).support) ⊕ (Σ i : μ, (P i).support)
  let x : I → k := Sum.elim (fun t ↦ (F t.1).coeff t.2.val) (fun t ↦ (P t.1).coeff t.2.val)
  let S := max 1 (max (univ.sup (fun i ↦ (F i).support.card)) (univ.sup (fun i ↦ (P i).support.card)))
  have hs : 1 ≤ (S : ℝ) := by dsimp [S]; exact_mod_cast le_max_left 1 _
  have hSF (i) : (F i).support.card ≤ S := (le_sup (f := fun i ↦ (F i).support.card) (mem_univ i)).trans
    ((le_max_left _ _).trans (le_max_right 1 _))
  have hSP (i) : (P i).support.card ≤ S := (le_sup (f := fun i ↦ (P i).support.card) (mem_univ i)).trans
    ((le_max_right _ _).trans (le_max_right 1 _))
  let Xv (v : AbsoluteValue k ℝ) := max (⨆ i, v (x i)) 1
  have hX (v) : 1 ≤ Xv v := le_max_right _ _
  have hFc (v : AbsoluteValue k ℝ) i a : v ((F i).coeff a) ≤ Xv v := by
    apply (coefficient_le_tupleSup v x _).trans (le_max_left _ _)
    by_cases hz : (F i).coeff a = 0
    · exact Or.inl hz
    · exact Or.inr ⟨Sum.inl ⟨i,a,mem_support_iff.mpr hz⟩,rfl⟩
  have hPc (v : AbsoluteValue k ℝ) i a : v ((P i).coeff a) ≤ Xv v := by
    apply (coefficient_le_tupleSup v x _).trans (le_max_left _ _)
    by_cases hz : (P i).coeff a = 0
    · exact Or.inl hz
    · exact Or.inr ⟨Sum.inr ⟨i,a,mem_support_iff.mpr hz⟩,rfl⟩
  have hlen (v : AbsoluteValue k ℝ) i : polynomialLength v (P i) ≤ S*Xv v := by
    apply (sum_le_sum (s := (P i).support) (fun a _ ↦ hPc v i a)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSP i) (zero_le_one.trans (hX v))
  let C := (totalWeight k:ℝ)*Real.log S + Height.logHeightAff x
  have hc : 0 ≤ C := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hs)) (logHeightAff_nonneg _)
  refine ⟨(q+1)*C,by positivity,?_⟩
  intro r s J _ i l b a
  let N := (4^r+4^s)*q+1
  have hPow (z : ℝ) : z * (z^(4^r : ℕ) * z^(4^s : ℕ))^q = z^N := by
    rw [← pow_add, ← pow_mul, pow_succ']
  have H (v : AbsoluteValue k ℝ) := iterateCoordinateForms_localBounds v F hF S hs hSF (Xv v) (hX v) (hFc v)
  have he := logHeightAff_le_of_local_affineFactor_pow x
    (fun j ↦ (segreFormSubstitution (P (i j)) (fun z ↦ iterateCoordinateForms F r (l j z))
      (fun z ↦ iterateCoordinateForms F s (b j z))).coeff (a j)) ((S:ℝ)^N) (one_le_pow₀ hs) N
    (fun v _ j ↦ ?_) (fun v j ↦ ?_)
  · apply he.trans
    have hN : N ≤ (q+1)*(4^r+4^s) := by
      have h₁ : 1 ≤ (4^r+4^s : ℕ) := Nat.succ_le_of_lt (by positivity)
      dsimp [N]
      rw [Nat.succ_mul,Nat.mul_comm q (4^r+4^s)]
      exact Nat.add_le_add_left h₁ _
    rw [Real.log_pow]
    calc _ = (N:ℝ)*C := by dsimp [C]; ring
         _ ≤ ((q+1)*(4^r+4^s):ℕ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hc
         _ = _ := by push_cast; ring
  · change _ ≤ (S:ℝ)^N*(Xv v)^N
    rw [← mul_pow, ← hPow]
    apply (abv_coeff_le_length _ _ _).trans
    apply (polynomialLength_segreFormSubstitution_le v (hP (i j))
      (A := ((S:ℝ)*Xv v)^(4^r : ℕ)) (B := ((S:ℝ)*Xv v)^(4^s : ℕ)) (by have := hX v; positivity)
      (by have := hX v; positivity) (fun z ↦ (H v r (l j z)).1) (fun z ↦ (H v s (b j z)).1)).trans
    apply mul_le_mul_of_nonneg_right (hlen v (i j))
    have := hX v
    positivity
  · change _ ≤ (Xv v.val)^N
    rw [← hPow]
    have hv := isNonarchimedean _ v.property
    have := hX v.val
    exact abv_coeff_segreFormSubstitution_le v.val hv (hP (i j)) (by positivity) (by positivity) (by positivity)
      (hPc _ _) (fun z ↦ (H _ r (l j z)).2 hv) (fun z ↦ (H _ s (b j z)).2 hv) (a j)

end GonalityDensity

#print axioms GonalityDensity.exists_height_bound_segre_quartic_iterates
