import DensityMordellLangOriginalChartNumerator
import DensityMordellLangActualProductHighIndex
import DensityMordellLangProjectionFrameEquations

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped ENNReal

/-- The actual inverse of a bounded integral frame has uniformly bounded
joint affine coefficient height. -/
theorem exists_uniform_inverseFrame_affineHeight
    {k α β : Type*} [Field k] [NumberField k] [Fintype α] [Fintype β] [DecidableEq α]
    (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Module.Basis β k (α → k),
      (∀ i j, ∃ t : ℕ, t ≤ B ∧ b i j = (t : k)) →
      logHeightAff (fun a : α × β ↦ projectionFrameInverse b a.1 a.2) ≤ C := by
  classical
  let S := {b : Module.Basis β k (α → k) // ∀ i j, ∃ t : ℕ, t ≤ B ∧ b i j = (t : k)}
  let f (b : S) (i : β) (j : α) : Fin (B+1) :=
    ⟨(b.property i j).choose, Nat.lt_succ_of_le (b.property i j).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro b c h
    apply Subtype.ext
    apply DFunLike.coe_injective
    funext i j
    have hh := congrArg (fun q : β → α → Fin (B+1) => (q i j).val) h
    exact (b.property i j).choose_spec.2.trans
      ((congrArg (fun t : ℕ => (t : k)) hh).trans (c.property i j).choose_spec.2.symm)
  letI : Finite S := Finite.of_injective f hf
  letI := Fintype.ofFinite S
  let h (b : S) := logHeightAff (fun a : α × β ↦ projectionFrameInverse b.val a.1 a.2)
  have hh (b : S) : 0 ≤ h b := logHeightAff_nonneg _
  exact ⟨∑ b, h b, sum_nonneg (fun b _ ↦ hh b),
    fun b hb ↦ single_le_sum (f := h) (fun b _ ↦ hh b) (mem_univ ⟨b,hb⟩)⟩

universe u

/-- The normalized sparse polynomial from a high-index original
numerator evaluates to the same actual tensor section, with a uniform
height loss linear in the ray degree and the weighted cost. -/
theorem exists_uniform_originalChartPolynomial_budget
    {k : Type u} [Field k] [NumberField k]
    {m : ℕ} (α γ : Fin (m+1) → Type u)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    (r : Fin (m+1) → ℕ) (B : ℕ) (U : ℝ) (hU : 0 ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧
    ∀ (b : ∀ i, Module.Basis (Option (γ i ⊕ Fin (r i))) k (α i → k)),
    (∀ i j l, ∃ t : ℕ, t ≤ B ∧ b i j l = (t : k)) →
    ∀ (A : Fin (m+1) → CommAlgCat.{u} k)
      (x : ∀ i, γ i ⊕ Fin (r i) → A i)
      (y : ∀ i, α i → A i),
      (∀ i j, y i j = MvPolynomial.aeval (x i) (originalProjectionAffineForm (b i) j)) →
    ∀ {J : Type u} [Finite J] (Q : J → MvPolynomial (Σ i, α i) k)
      (a : Fin (m+1) → ℕ) (D : ℕ) (H : Fin (m+1) → ℝ), (∀ i, 0 ≤ H i) →
    let w := fun i ↦ D*(a i)^2
    let W := ∑ i, (a i : ℝ)^2*(1+H i)
    (∀ j, ∀ e ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst e i ≤ w i) →
    (∃ o : Σ j : J, (Q j).support, (Q o.1).coeff o.2 = 1) →
    Height.logHeight (fun o : Σ j : J, (Q j).support ↦ (Q o.1).coeff o.2) ≤ U*D*W →
    ∀ j : J,
      let P := originalChartNumerator b (Q j)
      (∀ t ∈ P.support, ∀ i, monomialBlockDegree Sigma.fst t i ≤ w i) ∧
      logHeightAff (fun t : P.support ↦ P.coeff t.val) ≤ V*D*W ∧
      MvPolynomial.aeval (fun t : Σ i, γ i ⊕ Fin (r i) ↦
        finFieldTensorInclude k (m+1) A t.1 (x t.1 t.2)) P =
      MvPolynomial.aeval (fun t : Σ i, α i ↦
        finFieldTensorInclude k (m+1) A t.1 (y t.1 t.2)) (Q j) := by
  classical
  choose C hC hF using fun i : Fin (m+1) ↦
    exists_uniform_inverseFrame_affineHeight (k := k) (α := α i) (β := Option (γ i ⊕ Fin (r i))) B
  let extra : ℝ := totalWeight k *
    (Fintype.card (Σ i, α i) + Fintype.card (Σ i, γ i ⊕ Fin (r i)) + 1) * Real.log 2
  have he : 0 ≤ extra := by dsimp [extra]; positivity
  let V := U + (∑ i, C i) + extra
  refine ⟨V,add_nonneg (add_nonneg hU (sum_nonneg fun i _ ↦ hC i)) he,?_⟩
  intro b hb A x y hy J _ Q a D H hH w W hQ hNorm hQH j P
  obtain ⟨hP,hAPH,_⟩ := originalChartNumerator_degree_height b Q w hQ hNorm
  refine ⟨hP j,?_,?_⟩
  · have hh := Height.logHeightAff_comp_le
      (fun t : P.support ↦ (⟨j,t⟩ : Σ j : J, (originalChartNumerator b (Q j)).support))
      (fun o ↦ (originalChartNumerator b (Q o.1)).coeff o.2)
    refine hh.trans (hAPH.trans ?_)
    let C₀ := (∑ i, C i) + extra
    have hC₀ : 0 ≤ C₀ := add_nonneg (sum_nonneg fun i _ ↦ hC i) he
    have hbnd (i : Fin (m+1)) :
        logHeightAff (fun a : α i × Option (γ i ⊕ Fin (r i)) ↦ projectionFrameInverse (b i) a.1 a.2) +
          extra ≤ C₀ :=
      (add_le_add_left (hF i (b i) (hb i)) extra).trans
        (add_le_add_left (single_le_sum (fun j _ ↦ hC j) (mem_univ i)) extra)
    have hsum : (∑ i, (w i : ℝ)) ≤ D*W := by
      calc
        _ ≤ ∑ i, (D : ℝ)*((a i : ℝ)^2*(1+H i)) := by
          apply Finset.sum_le_sum
          intro i _
          dsimp [w]
          push_cast
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _)
            (show 1 ≤ 1+H i by linarith [hH i])) (Nat.cast_nonneg _)
        _ = _ := by rw [← Finset.mul_sum]
    have hprod := mul_le_mul_of_nonneg_right hsum hC₀
    have hsum' := Finset.sum_le_sum (s := (univ : Finset (Fin (m+1)))) (fun i _ ↦
      mul_le_mul_of_nonneg_left (hbnd i) (Nat.cast_nonneg (α := ℝ) (w i)))
    rw [← Finset.sum_mul] at hsum'
    change _ + (∑ i, (w i : ℝ) * (_ + extra)) ≤ _
    dsimp [V,C₀] at hprod hsum' ⊢
    nlinarith only [hQH,hprod,hsum']
  · rw [aeval_originalChartNumerator b x (fun i ↦ finFieldTensorInclude k (m+1) A i)]
    simp only [← hy]

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_inverseFrame_affineHeight
#print axioms GonalityDensity.exists_uniform_originalChartPolynomial_budget
