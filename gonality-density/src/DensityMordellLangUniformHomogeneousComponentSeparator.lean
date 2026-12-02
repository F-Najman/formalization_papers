import DensityMordellLangGraphComponentSeparator
import DensityMordellLangBoundedHomogeneousSeparatorPencil
import DensityMordellLangUniformCenterFreeNormalization
import DensityMordellLangGraphCutCoefficientBudget
import DensityMordellLangDominatingGraphLinearForm
import DensityMordellLangSelectedChartPointHeight

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1300000 in
/-- Uniform arithmetic separation of a selected homogeneous component from
the other full-dimensional components of a cut tuple of fixed degrees.
The competitor budget is fixed before the choice of cutting equations. -/
theorem exists_uniform_homogeneous_component_separator
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Nonempty σ] [Fintype ι]
    {r : ℕ} (j : Fin r) (d : ι → ℕ) (D : ℕ) (hD : ∀ i, d i ≤ D) (B : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : ι → MvPolynomial σ k), (∀ i, (F i).IsHomogeneous (d i)) →
      let I := Ideal.span (Set.range F)
      ringKrullDim (MvPolynomial σ k ⧸ I) = r →
      ∀ (p : Ideal (MvPolynomial σ k)) [p.IsPrime],
        I ≤ p → p.IsHomogeneous (homogeneousSubmodule σ k) →
        ringKrullDim (MvPolynomial σ k ⧸ p) = r →
        ∀ {J : Type} [Fintype J] [Nonempty J], Fintype.card J ≤ B →
        ∀ (q : J → Ideal (MvPolynomial σ k)) [∀ t, (q t).IsPrime],
          (∀ t, I ≤ q t ∧ ringKrullDim (MvPolynomial σ k ⧸ q t) = r ∧ q t ≠ p) →
          ∃ T : MvPolynomial σ k, T.IsHomogeneous E ∧ T ≠ 0 ∧ T ∈ p ∧ (∀ t, T ∉ q t) ∧
            T.logHeight ≤ C * (1 + ∑ i, (F i).logHeight) := by
  classical
  obtain ⟨B₀,hNorm⟩ := exists_uniform_centerFree_normalization_by_degrees (k := k) (σ := σ) d r
  obtain ⟨B₁,E₀,A₀,A₁,hA₀,hA₁,hSep⟩ :=
    exists_uniform_graph_component_separator (k := k) (σ := σ) (r := r) d D hD
  let E := max 1 E₀
  obtain ⟨A₂,hA₂,hPencil⟩ :=
    exists_uniform_bounded_homogeneous_separator_before_pullback (k := k) (σ := σ) (ι := Fin (r+1)) E B
  let S : ℕ := 2 ^ (Fintype.card (σ ⊕ Fin r) * max D 1)
  let N := Fintype.card (ι ⊕ Fin r) * S
  let W : ℝ := totalWeight k
  let U := (Fintype.card σ : ℝ) * W * Real.log (B₀+1) + W * Real.log (Fintype.card σ)
  let V := (Fintype.card (Fin (r+1) × σ) : ℝ) * W * Real.log (max B₀ B₁+1)
  let W₀ := A₀ + A₁ * (W * Real.log S + N * (U + W * Real.log 2))
  let W₁ := A₁ * N
  let W₂ := E * (V + W * ((Fintype.card (Fin (r+1)) : ℝ) * Real.log 2 + Real.log (Fintype.card σ)))
  have hσ : 1 ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hS : 1 ≤ S := one_le_pow₀ (by decide)
  have hlσ : 0 ≤ Real.log (Fintype.card σ) := Real.log_nonneg hσ
  have hB₀ : 0 ≤ Real.log ((B₀ : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B₀])
  have hB₁ : 0 ≤ Real.log ((max B₀ B₁ : ℕ) + (1 : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (max B₀ B₁)])
  have hU : 0 ≤ U := by dsimp [U,W]; positivity
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀,W]; positivity
  have hW₁ : 0 ≤ W₁ := by dsimp [W₁]; positivity
  have hW₂ : 0 ≤ W₂ := by dsimp [W₂,V,W]; positivity
  let Budget := A₂ * (1 + W₀ + W₁) + W₂
  refine ⟨E, (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 E₀)), Budget,
    by dsimp [Budget]; positivity,?_⟩
  intro F hF I hdim p _ hp hph hpdim J _ _ hJ q _ hq
  have hI : I ≠ ⊤ := fun htop ↦ (inferInstance : p.IsPrime).ne_top (top_unique (htop ▸ hp))
  obtain ⟨M,hM,hfin,_,hCenter⟩ := hNorm F hF hI hdim
  let L := projectionLinearForm (fun i a ↦ (M i a : k))
  let H := ∑ i, (F i).logHeight
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ ↦ MvPolynomial.logHeight_nonneg _)
  have hc (i : ι) : ∃ c : k, c ≠ 0 ∧ ∀ a, logHeight₁ ((c • F i).coeff a) ≤ (F i).logHeight := by
    by_cases hz : F i = 0
    · exact ⟨1,one_ne_zero,fun a ↦ by simp [hz]⟩
    · obtain ⟨a,ha⟩ := support_nonempty.mpr hz
      have ha₀ := mem_support_iff.mp ha
      refine ⟨((F i).coeff a)⁻¹, inv_ne_zero ha₀, fun b ↦ ?_⟩
      rw [smul_eq_C_mul,coeff_C_mul,mul_comm, ← div_eq_mul_inv]
      exact logHeight₁_coeff_div_le_projective (F i) a ha₀ b
  choose v hv hV using hc
  let G (i : ι) := v i • F i
  have he : Ideal.span (Set.range G) = I := ideal_span_range_smul_polynomials F v hv
  have hG (i : ι) : (G i).IsHomogeneous (d i) := by
    rw [show G i = C (v i) * F i from smul_eq_C_mul _ _]
    exact (hF i).C_mul _
  have hGA (i : ι) (a : σ →₀ ℕ) : logHeight₁ ((G i).coeff a) ≤ H :=
    (hV i a).trans (single_le_sum (f := fun i ↦ (F i).logHeight) (fun _ _ ↦ MvPolynomial.logHeight_nonneg _) (mem_univ i))
  have hL (i : Fin r) : (L i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro a _
    exact (isHomogeneous_X k a).C_mul _
  have hlB (i : Fin r) (a : σ →₀ ℕ) : logHeight₁ ((L i).coeff a) ≤ U := by
    change logHeight₁ ((∑ t, C (M i t : k) * X t).coeff a) ≤ _
    rw [coeff_sum]
    refine (logHeight₁_sum_le univ _).trans ?_
    have ht (t : σ) : logHeight₁ ((C (M i t : k) * X t).coeff a) ≤ W * Real.log (B₀+1) := by
      rw [coeff_C_mul, coeff_X]
      split
      · rw [mul_one, NumberField.logHeight₁_natCast, ← NumberField.totalWeight_eq_finrank]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        by_cases hz : M i t = 0
        · simp only [hz,Nat.cast_zero,Real.log_zero]
          exact hB₀
        · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
          exact_mod_cast (hM i t).trans (Nat.le_succ B₀)
      · rw [mul_zero,logHeight₁_zero]
        exact mul_nonneg (by dsimp [W]; positivity) hB₀
    have hh := Finset.sum_le_sum (s := (univ : Finset σ)) (fun t _ ↦ ht t)
    rw [Finset.sum_const,nsmul_eq_mul,card_univ] at hh
    dsimp [U,W]
    simpa [mul_assoc, add_comm] using add_le_add_left hh
      ((totalWeight k : ℝ) * Real.log (Fintype.card σ))
  obtain ⟨_,hSup,hGraph⟩ := graphCut_coefficient_budget G L d hG hL D hD H U hH hU hGA hlB
  have hfinG : ((Ideal.Quotient.mkₐ k (Ideal.span (Set.range G))).comp (MvPolynomial.aeval L)).toRingHom.Finite := by
    rw [he]
    exact hfin
  have hdimG : ringKrullDim (MvPolynomial σ k ⧸ Ideal.span (Set.range G)) ≤ r := by rw [he,hdim]
  have hCenterG : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      ((Ideal.span (Set.range G)) ⊔ Ideal.span (Set.range L)).radical := by
    rw [he]
    exact hCenter
  obtain ⟨c,hc,hTests⟩ := hSep G hG M hfinG hdimG hCenterG S hS hSup
  obtain ⟨P,hP,hPD,hPH,hTest⟩ := hTests p (he.symm ▸ hp) hpdim
  have hPH' : P.logHeight ≤ W₀ + W₁ * H := by
    have hPH'' := hPH.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_right hGraph (W * Real.log S)) hA₁) A₀)
    refine hPH''.trans_eq ?_
    dsimp [W₀,W₁,N,W]
    ring
  let A : Fin (r+1) → σ → k := Fin.cases (fun a ↦ (c a : k)) (fun i a ↦ (M i a : k))
  have hPp : projectionPullback A P ∈ p := (hTest p (he.symm ▸ hp) hpdim).mpr rfl
  have hPq (t : J) : projectionPullback A P ∉ q t :=
    fun ht ↦ (hq t).2.2 ((hTest (q t) (he.symm ▸ (hq t).1) (hq t).2.1).mp ht)
  have hLq (t : J) : projectionLinearForm A j.succ ∉ q t :=
    graphLinearForm_notMem_fullDimension I (q t) (hq t).1 _ hfin (hq t).2.1 j
  obtain ⟨T,hT,hTp,hTq,hTH⟩ := hPencil hJ A P hP (hPD.trans (le_max_right _ _)) j.succ p hph hPp q hPq hLq
  let t₀ : J := Classical.choice inferInstance
  have hT₀ : T ≠ 0 := by
    intro hz
    exact hTq t₀ (by simp [hz])
  have hA : (fun ij : Fin (r+1) × σ ↦ A ij.1 ij.2) ≠ 0 := by
    intro hz
    apply hLq t₀
    have hzero (a : σ) : A j.succ a = 0 := congrFun hz (j.succ,a)
    rw [show projectionLinearForm A j.succ = 0 by simp [projectionLinearForm,hzero]]
    exact (q t₀).zero_mem
  let a : Fin (r+1) × σ → ℕ := fun ij ↦ Fin.cases (fun t ↦ c t) M ij.1 ij.2
  have ha (u : Fin (r+1) × σ) : a u ≤ max B₀ B₁ := by
    rcases u with ⟨i,t⟩
    cases i using Fin.cases with
    | zero => exact ((single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ t)).trans hc).trans (le_max_right _ _)
    | succ i => exact (hM i t).trans (le_max_left _ _)
  have hAV : Height.logHeight (fun ij : Fin (r+1) × σ ↦ A ij.1 ij.2) ≤ V := by
    have heq : (fun ij : Fin (r+1) × σ ↦ A ij.1 ij.2) = fun u ↦ (a u : k) := by
      funext u
      rcases u with ⟨i,t⟩
      cases i using Fin.cases <;> rfl
    rw [heq]
    exact (Height.logHeight_le_logHeightAff _).trans
      (logHeightAff_nat_row_le (k := k) a (max B₀ B₁) ha)
  have ht := logHeight_projectionPullback_le_degree A hA hT₀ hT
  refine ⟨projectionPullback A T,projectionPullback_homogeneous A hT,fun hz ↦ hTq t₀ (hz ▸ (q t₀).zero_mem),hTp,hTq,?_⟩
  refine ht.trans ?_
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hPH' 1) hA₂
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hAV
    (W * ((Fintype.card (Fin (r+1)) : ℝ) * Real.log 2 + Real.log (Fintype.card σ)))) (Nat.cast_nonneg E : (0 : ℝ) ≤ E)
  dsimp [Budget,W₂]
  nlinarith [hTH,h1,h2,mul_nonneg hA₂ hW₁, mul_nonneg (add_nonneg hA₂ (mul_nonneg hA₂ hW₀)) hH,
    mul_nonneg hW₂ hH]

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneous_component_separator
