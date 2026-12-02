import DensityMordellLangDeformedCutCosts

/-! # Original-cut bounds for the first coefficient of a deformed minor -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] {r : ℕ}

private theorem deformationWeight_zero (w : Fin (r+1) → ℕ) :
    deformationWeight w 0 = w 0 := by
  unfold deformationWeight
  rw [Function.comp_apply, Equiv.swap_apply_left]
  rfl

private theorem deformationWeight_succ (w : Fin (r+1) → ℕ) :
    deformationWeight w ∘ Fin.succ = Fin.cases 0 (w ∘ Fin.succ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · unfold deformationWeight
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right]
    rfl
  · have h₀ : (Fin.succ (Fin.succ j) : Fin ((r+1)+1)) ≠ 0 := Fin.succ_ne_zero _
    have h₁ : (Fin.succ (Fin.succ j) : Fin ((r+1)+1)) ≠ Fin.succ 0 :=
      (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
    unfold deformationWeight
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₀ h₁]
    rfl

/-- Bound the arithmetic costs of the actual deformed Macaulay determinant
by the original normalized cutting equations. The deformation coordinate
has zero weight in the degree estimate. -/
theorem deformed_criticalMinor_bounds
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (v : σ) (e : σ → ℕ) (N : ℕ)
    (s : Finset (σ × (σ →₀ ℕ))) (B : Finset (σ →₀ ℕ)) (row : (s ⊕ B) ↪ (σ →₀ ℕ))
    (h₁ : ∀ i, ∃ a : (σ ⊕ Fin r) →₀ ℕ, (f i).coeff a = 1)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ)) ≤ W w)
    (hs : s.card = (Fintype.card σ).multichoose (N+1))
    (hB : B.card ≤ (Fintype.card σ + N).choose N) :
    let P := projectionColumnEquations (expandedDiagonalCuts f e) v s B
    let shift := Sum.elim (fun t : s ↦ t.val.2) (fun j : B ↦ j.val)
    let D := (macaulayMatrix P row shift).det
    let C₁ := (Fintype.card σ).multichoose (N+1)
    let C₀ := (Fintype.card σ + N).choose N
    (∀ w, D.weightedTotalDegree (deformationWeight w) ≤ C₁ * W w + C₀ * w 0) ∧
    D.logHeight ≤ C₁ * (h + totalWeight k * (Real.log 3 + Real.log (2 * m + 1))) +
      C₀ * totalWeight k * Real.log 2 := by
  classical
  intro P shift D C₁ C₀
  let j : σ ⊕ Fin (r+1) → σ ⊕ Fin ((r+1)+1) := Sum.map id Fin.succ
  have hj : Function.Injective j :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
  let G : MvPolynomial (σ ⊕ Fin ((r+1)+1)) k := X (.inr 0) - X (.inl v)
  have hG : G ≠ 0 := sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by simp))
  have hP : ∀ j, P j ≠ 0 := by
    rintro (t | b)
    · apply (map_ne_zero_iff _ (rename_injective _ hj)).mpr
      intro hz
      have hh := congrArg (expandedDeformationAtZero (k := k) (r := r)) hz
      rw [expandedDiagonalCuts_atZero, map_zero] at hh
      obtain ⟨a, ha⟩ := h₁ t.val.1
      simp [hh] at ha
    · exact hG
  constructor
  · intro w
    have hz (a : σ →₀ ℕ) : Finsupp.weight (0 : σ → ℕ) a = 0 := by simp [Finsupp.weight]
    have hD : D.weightedTotalDegree (deformationWeight w) ≤
        ∑ x, (P x).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (deformationWeight w)) := by
      simpa only [D, hz, add_zero, sum_const_zero, Nat.sub_zero] using
        macaulay_det_weighted_degree P row shift 0 (deformationWeight w)
    have hcut (t : s) : (P (.inl t)).weightedTotalDegree
        (Sum.elim (0 : σ → ℕ) (deformationWeight w)) ≤ W w := by
      change (rename j (expandedDiagonalCuts f e t.val.1)).weightedTotalDegree _ ≤ _
      rw [weightedTotalDegree_rename_of_injective hj,
        show Sum.elim (0 : σ → ℕ) (deformationWeight w) ∘ j =
          Sum.elim (0 : σ → ℕ) (deformationWeight w ∘ Fin.succ) by
          funext a; cases a <;> rfl, deformationWeight_succ]
      exact (weightedTotalDegree_expandedDiagonalCuts_le f e _ _).trans (hW _ _)
    have hgraph (b : B) : (P (.inr b)).weightedTotalDegree
        (Sum.elim (0 : σ → ℕ) (deformationWeight w)) ≤ w 0 := by
      have hh := projectionGraphEquation_weightedTotalDegree_le (k := k) v (deformationWeight w)
      rwa [deformationWeight_zero] at hh
    apply hD.trans
    rw [Fintype.sum_sum_type]
    apply Nat.add_le_add
    · simpa [C₁, ← hs] using sum_le_sum (s := (univ : Finset s)) (fun t _ ↦ hcut t)
    · have hsum : (∑ b : B, (P (.inr b)).weightedTotalDegree
          (Sum.elim (0 : σ → ℕ) (deformationWeight w))) ≤ B.card * w 0 := by
        simpa using sum_le_sum (s := (univ : Finset B)) (fun b _ ↦ hgraph b)
      exact hsum.trans (Nat.mul_le_mul_right _ hB)
  · let Q := totalWeight k
    let L : ℝ := Real.log (2 * m + 1)
    let A : ℝ := h + Q * (Real.log 3 + L)
    let Z : ℝ := Q * Real.log 2
    have hQ : (0 : ℝ) ≤ Q := by positivity
    have hZ : 0 ≤ Z := mul_nonneg hQ (Real.log_nonneg (by norm_num))
    have hcut (t : s) : (P (.inl t)).logHeight + Q * Real.log #(P (.inl t)).support ≤ A := by
      change (rename j (expandedDiagonalCuts f e t.val.1)).logHeight +
        Q * Real.log #(rename j (expandedDiagonalCuts f e t.val.1)).support ≤ _
      rw [MvPolynomial.logHeight_rename _ hj, support_rename_of_injective hj,
        card_image_of_injective _ (Finsupp.mapDomain_injective hj)]
      have hlog := (logHeight_expandedDiagonalCuts_le f e t.val.1 (h₁ _)).trans
        (add_le_add_left (hH _) _)
      have hsupp : Real.log #(expandedDiagonalCuts f e t.val.1).support ≤ L := by
        apply Real.log_le_log (by
          have hp := card_pos.mpr (MvPolynomial.support_nonempty.mpr (hP (.inl t)))
          change 0 < #(rename j (expandedDiagonalCuts f e t.val.1)).support at hp
          rw [support_rename_of_injective hj, card_image_of_injective _
            (Finsupp.mapDomain_injective hj)] at hp
          exact_mod_cast hp)
        exact_mod_cast (card_support_expandedDiagonalCuts_le f e t.val.1).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hm _)) 1)
      exact (add_le_add hlog (mul_le_mul_of_nonneg_left hsupp hQ)).trans_eq (by dsimp [A, L]; ring)
    have hgraph (b : B) : (P (.inr b)).logHeight + Q * Real.log #(P (.inr b)).support ≤ Z := by
      change G.logHeight + Q * Real.log #G.support ≤ _
      have h₀ : G.logHeight = 0 := projectionBinomial_logHeight_eq_zero _ _
      rw [h₀, zero_add]
      exact mul_le_mul_of_nonneg_left
        (projectionBinomial_log_card_support_le _ _ (by simp)) hQ
    have hD := macaulay_det_logHeight_of_injective P hP row shift
    rw [mul_sum, ← sum_add_distrib, Fintype.sum_sum_type] at hD
    apply hD.trans
    have hZeq : (C₀ : ℝ) * Z = (C₀ : ℝ) * Q * Real.log 2 := by dsimp [Z]; ring
    rw [← hZeq]
    change _ ≤ (C₁ : ℝ) * A + (C₀ : ℝ) * Z
    apply add_le_add
    · simpa [C₁, ← hs, nsmul_eq_mul] using sum_le_sum (s := (univ : Finset s)) (fun t _ ↦ hcut t)
    · have hBR : (B.card : ℝ) ≤ C₀ := by exact_mod_cast hB
      have hsum : (∑ b : B, ((P (.inr b)).logHeight + Q * Real.log #(P (.inr b)).support)) ≤
          B.card * Z := by
        simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset B)) (fun b _ ↦ hgraph b)
      exact hsum.trans (mul_le_mul_of_nonneg_right hBR hZ)

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "E₀" => FractionRing K₀[X]

/-- From normalized original cuts, produce the explicit deformed
determinant and its first nonzero coefficient with arithmetic bounds in
the original parameters and retained coordinate. -/
theorem exists_deformed_criticalMinor_initial_bounds
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (v : σ) (e : σ → ℕ)
    (he : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ e i)
    (h₁ : ∀ i, ∃ a : (σ ⊕ Fin r) →₀ ℕ, (f i).coeff a = 1)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ)) ≤ W w) :
    letI := deformationParameterAlgebra (k := k) (r := r)
    let N := ∑ i, (e i - 1)
    let F := expandedDiagonalCuts f e
    let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := E₀) (F i)))
    let A := MvPolynomial σ E₀ ⧸ I
    let B := criticalLowMonomials σ N
    let C₁ := (Fintype.card σ).multichoose (N+1)
    let C₀ := (Fintype.card σ + N).choose N
    ∃ hF : Module.Finite E₀ A, letI := hF
      ∃ (s : Finset (σ × (σ →₀ ℕ))) (row : (s ⊕ B) ↪ (σ →₀ ℕ)),
        (∀ t ∈ s, t.2.degree + e t.1 = N+1) ∧ s.card = C₁ ∧
        (∀ j, (row j).degree ≤ N+1) ∧
        let P := projectionColumnEquations F v s B
        let D := (macaulayMatrix P row (Sum.elim (fun t : s ↦ t.val.2) (fun j : B ↦ j.val))).det
        let T := deformationPolynomial D
        let D₀ := T.coeff T.natTrailingDegree
        (Algebra.lsmul E₀ E₀ A (Ideal.Quotient.mk I (X v))).charpoly ∣ normVariableMap (K := E₀) D ∧
        D₀ ≠ 0 ∧
        (∀ w, D₀.weightedTotalDegree w ≤ C₁ * W w + C₀ * w 0) ∧
        D₀.logHeight ≤ C₁ * (h + totalWeight k * (Real.log 3 + Real.log (2 * m + 1))) +
          C₀ * totalWeight k * Real.log 2 := by
  classical
  let := deformationParameterAlgebra (k := k) (r := r)
  intro N F I A B C₁ C₀
  obtain ⟨hF, s, row, hshift, hs, hrow, hD, hχ⟩ := exists_deformed_criticalLayer_minor f v e he
  have hB : B.card ≤ C₀ := by
    let incl : B ↪ (σ →₀ ℕ) := Function.Embedding.subtype _
    have hcard := card_le_choose_of_fibreDegreePool N incl
      (fun j ↦ (mem_criticalLowMonomials N _).mp j.property)
    simpa [C₀] using hcard
  obtain ⟨hdeg, hheight⟩ := deformed_criticalMinor_bounds f v e N s B row h₁ h m hH hm W hW hs hB
  obtain ⟨hD₀, _, hD₀deg, hD₀height⟩ := deformationPolynomial_initial_ne_zero_and_bounds _ hD
  exact ⟨hF, s, row, hshift, hs, hrow, hχ, hD₀,
    fun w ↦ (hD₀deg w).trans (hdeg w), hD₀height.trans hheight⟩

end GonalityDensity

#print axioms GonalityDensity.deformed_criticalMinor_bounds
#print axioms GonalityDensity.exists_deformed_criticalMinor_initial_bounds
