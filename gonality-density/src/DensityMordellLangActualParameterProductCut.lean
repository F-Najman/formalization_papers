import DensityMordellLangParameterChartProperCut
import DensityMordellLangNormProductCut

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped ENNReal

/-- The parameter coordinates in the actual chart of a normalized factor. -/
noncomputable def factorParameterChartCoordinates
    {k F σ : Type*} [Field k] [Field F] [Algebra k F] [Fintype σ] {r : ℕ}
    (M : Fin (r+1) → σ → ℕ) (j : Fin (r+1)) (y : σ → F) (i : Fin r) : F :=
  MvPolynomial.aeval y (projectionLinearForm (fun a b ↦ (M a b : k)) (j.succAbove i)) /
  MvPolynomial.aeval y (projectionLinearForm (fun a b ↦ (M a b : k)) j)

noncomputable def factorParameterFrameCost
    (k σ : Type*) [Field k] [NumberField k] [Fintype σ] (r B : ℕ) : ℝ :=
  (Fintype.card (Fin (r+1) × σ) : ℝ) * totalWeight k * Real.log (B+1) +
    totalWeight k * ((Fintype.card (Fin (r+1)) : ℝ) * Real.log 2 + Real.log (Fintype.card σ))

/-- The affine product theorem applied to a projected polynomial gives a
genuine proper cut of one selected original component, with the height cost
of the homogeneous linear pullback made explicit. -/
theorem exists_actual_parameter_product_cut_with_order
    {k F : Type*} [Field k] [NumberField k] [Field F] [Algebra k F] {m : ℕ}
    (r : Fin (m+1) → ℕ) (σ : Fin (m+1) → Type*)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    {τ : Type*} [Fintype τ] (index : τ ≃ (Σ i, Fin (r i)))
    (order : Equiv.Perm (Fin (m+1))) (B b : ℕ) (U θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 1 ≤ C ∧
      ∀ (M : ∀ i, Fin (r i+1) → σ i → ℕ), (∀ i l j, M i l j ≤ B) →
      ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
      (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
        (projectionPullback (fun j l ↦ (M i j l : k))))) →
      ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → F),
      (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (M i l a : k)) (j i)) ≠ 0) →
      ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
      (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ) / a i.succ) →
      ∀ D : ℕ, 0 < D →
      let w := fun i : Fin (m+1) ↦ D*(a (order i).rev)^2
      ∀ L : ℕ, (∀ i, w i ≤ L) →
      ∀ (P : MvPolynomial τ k) (H : ℝ), P ≠ 0 → 0 ≤ H →
      (∀ i, P.degreeOf i ≤ b*w (index i).1) → P.logHeight ≤ U*(H+L+1) →
      ((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ≤
        weightedIndex (fun i ↦ w (index i).1) (fun i ↦ factorParameterChartCoordinates (k := k)
          (M (index i).1) (j (index i).1) (y (index i).1) (index i).2) (MvPolynomial.map (algebraMap k F) P) →
      ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
        T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
        (T.totalDegree : ℝ) ≤ A ∧
        (w i : ℝ) * T.logHeight ≤ A*(H+L+1) + A*L*factorParameterFrameCost k (σ i) (r i) B := by
  classical
  obtain ⟨A,hA,C,hC,hcut⟩ := exists_block_cut_after_norm_degree_overhead
    (k := k) (τ := τ) (F := F) (fun _ ↦ 0) b U θ hθ
  refine ⟨A,hA,C,hC,?_⟩
  intro M hM p _ hp j y hy a ha hgap D hD w L hL P H hP hH hPD hPH hidx
  let z (i : τ) := factorParameterChartCoordinates (k := k) (M (index i).1) (j (index i).1) (y (index i).1) (index i).2
  have hl (j : Fin (m+1)) : D*(a j.rev)^2 ≤ L := by
    simpa [w] using hL (order.symm j)
  obtain ⟨i',Q,hQ,hQz,hQpos,hQD,hQH⟩ :=
    hcut (fun x ↦ order (index x).1) a ha hgap D hD L hl P H z hP hH (by simpa [w] using hPD) hPH hidx
  let i := order.symm i'
  have hQH' : (w i : ℝ) * Q.logHeight ≤ A * (H + L + 1) := by
    simpa [w,i] using hQH
  let fiber : {a : τ // order (index a).1 = i'} ≃ {a : (Σ i, Fin (r i)) // Sigma.fst a = i} :=
    { toFun := fun a ↦ ⟨index a.1,by simpa [i] using congrArg order.symm a.2⟩
      invFun := fun b ↦ ⟨index.symm b.1, by
        simpa [i] using congrArg order b.2⟩
      left_inv := fun a ↦ Subtype.ext (index.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (index.apply_symm_apply b.1) }
  let eAux (i : Fin (m+1)) : {a : (Σ i, Fin (r i)) // Sigma.fst a = i} ≃ Fin (r i) :=
    { toFun := fun a ↦ a.2 ▸ a.1.2
      invFun := fun b ↦ ⟨⟨i,b⟩,rfl⟩
      left_inv := by rintro ⟨⟨i',b⟩,h⟩; cases h; rfl
      right_inv := fun _ ↦ rfl }
  let e := fiber.trans (eAux i)
  let Q' := MvPolynomial.rename e Q
  have hQ' : Q' ≠ 0 := fun h ↦ hQ ((MvPolynomial.rename_injective _ e.injective) (by simpa using h))
  have hD' : Q'.totalDegree = Q.totalDegree := totalDegree_renameEquiv e _
  have hH' : Q'.logHeight = Q.logHeight := logHeight_rename _ e.injective
  have hQ'z : MvPolynomial.aeval (factorParameterChartCoordinates (k := k) (M i) (j i) (y i)) Q' = 0 := by
    change MvPolynomial.aeval _ (MvPolynomial.rename e Q) = 0
    rw [MvPolynomial.aeval_rename]
    change MvPolynomial.aeval ((factorParameterChartCoordinates (k := k) (M i) (j i) (y i)) ∘ e) Q = 0
    convert hQz using 3
    funext a
    have hzinv (t : Fin (r i)) : z (e.symm t).val =
        factorParameterChartCoordinates (k := k) (M i) (j i) (y i) t := by
      change z (index.symm ⟨i,t⟩) = _
      exact congrArg (fun v : Σ i, Fin (r i) ↦
        factorParameterChartCoordinates (k := k) (M v.1) (j v.1) (y v.1) v.2)
        (index.apply_symm_apply ⟨i,t⟩)
    exact (hzinv (e a)).symm.trans (congrArg (fun s ↦ z s.val) (e.symm_apply_apply a))
  obtain ⟨T,hT,hTD,hTp,hTy,hTH⟩ := exists_proper_projective_cut_of_parameterChart
    B (M i) (hM i) (p i) (hp i) (j i) (y i) Q' hQ' (hy i) hQ'z
  refine ⟨i,T,hTD ▸ hT,hTp,hTy,?_,?_,?_⟩
  · rwa [hTD,hD']
  · rwa [hTD,hD']
  · have hTH' : T.logHeight ≤ Q.logHeight + (Q.totalDegree : ℝ) * factorParameterFrameCost k (σ i) (r i) B := by
      simpa only [hD',hH',factorParameterFrameCost] using hTH
    have hc : 0 ≤ factorParameterFrameCost k (σ i) (r i) B := by
      unfold factorParameterFrameCost
      have hB : 0 ≤ Real.log ((B : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
      have hσ : 0 ≤ Real.log (Fintype.card (σ i)) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
      positivity
    have hwi : (w i : ℝ) ≤ L := by exact_mod_cast hL i
    have hX := mul_le_mul_of_nonneg_left hTH' (Nat.cast_nonneg (α := ℝ) (w i))
    have hY := mul_le_mul_of_nonneg_right
      (mul_le_mul hwi hQD (Nat.cast_nonneg (α := ℝ) Q.totalDegree) (Nat.cast_nonneg (α := ℝ) L)) hc
    nlinarith only [hX,hY,hQH']

theorem exists_actual_parameter_product_cut_reindexed
    {k F : Type*} [Field k] [NumberField k] [Field F] [Algebra k F] {m : ℕ}
    (r : Fin (m+1) → ℕ) (σ : Fin (m+1) → Type*)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    {τ : Type*} [Fintype τ] (index : τ ≃ (Σ i, Fin (r i)))
    (B b : ℕ) (U θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 1 ≤ C ∧
      ∀ (M : ∀ i, Fin (r i+1) → σ i → ℕ), (∀ i l j, M i l j ≤ B) →
      ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
      (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
        (projectionPullback (fun j l ↦ (M i j l : k))))) →
      ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → F),
      (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (M i l a : k)) (j i)) ≠ 0) →
      ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
      (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ) / a i.succ) →
      ∀ D : ℕ, 0 < D →
      let w := fun i : Fin (m+1) ↦ D*(a i.rev)^2
      ∀ L : ℕ, (∀ i, w i ≤ L) →
      ∀ (P : MvPolynomial τ k) (H : ℝ), P ≠ 0 → 0 ≤ H →
      (∀ i, P.degreeOf i ≤ b*w (index i).1) → P.logHeight ≤ U*(H+L+1) →
      ((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ≤
        weightedIndex (fun i ↦ w (index i).1) (fun i ↦ factorParameterChartCoordinates (k := k)
          (M (index i).1) (j (index i).1) (y (index i).1) (index i).2) (MvPolynomial.map (algebraMap k F) P) →
      ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
        T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
        (T.totalDegree : ℝ) ≤ A ∧
        (w i : ℝ) * T.logHeight ≤ A*(H+L+1) + A*L*factorParameterFrameCost k (σ i) (r i) B :=
  exists_actual_parameter_product_cut_with_order r σ index (Equiv.refl _) B b U θ hθ

theorem exists_actual_parameter_product_cut
    {k F : Type*} [Field k] [NumberField k] [Field F] [Algebra k F] {m : ℕ}
    (r : Fin (m+1) → ℕ) (σ : Fin (m+1) → Type*)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    (B b : ℕ) (U θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 1 ≤ C ∧
      ∀ (M : ∀ i, Fin (r i+1) → σ i → ℕ), (∀ i l j, M i l j ≤ B) →
      ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
      (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
        (projectionPullback (fun j l ↦ (M i j l : k))))) →
      ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → F),
      (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (M i l a : k)) (j i)) ≠ 0) →
      ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
      (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ) / a i.succ) →
      ∀ D : ℕ, 0 < D →
      let w := fun i : Fin (m+1) ↦ D*(a i.rev)^2
      ∀ L : ℕ, (∀ i, w i ≤ L) →
      ∀ (P : MvPolynomial (Σ i, Fin (r i)) k) (H : ℝ), P ≠ 0 → 0 ≤ H →
      (∀ i, P.degreeOf i ≤ b*w i.1) → P.logHeight ≤ U*(H+L+1) →
      ((Nat.card (Σ i, Fin (r i)) + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ≤
        weightedIndex (w ∘ Sigma.fst) (fun i ↦ factorParameterChartCoordinates (k := k)
          (M i.1) (j i.1) (y i.1) i.2) (MvPolynomial.map (algebraMap k F) P) →
      ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
        T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
        (T.totalDegree : ℝ) ≤ A ∧
        (w i : ℝ) * T.logHeight ≤ A*(H+L+1) + A*L*factorParameterFrameCost k (σ i) (r i) B :=
  exists_actual_parameter_product_cut_reindexed r σ (Equiv.refl _) B b U θ hθ

end GonalityDensity

#print axioms GonalityDensity.exists_actual_parameter_product_cut

#print axioms GonalityDensity.exists_actual_parameter_product_cut_reindexed

#print axioms GonalityDensity.exists_actual_parameter_product_cut_with_order
