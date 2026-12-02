import DensityMordellLangFiniteLinearProjectionCut
import DensityMordellLangProjectiveBlockEquation
import DensityMordellLangSelectedChartPointHeight
import DensityMordellLangResidueCoordinates

namespace GonalityDensity

open MvPolynomial Height AdmissibleAbsValues TauCeti

/-- Dehomogenizing the parameter frame induces an injective map to the
function field of the chosen component. -/
theorem parameterChart_aeval_injective
    {k σ : Type*} [Field k] [Fintype σ] {r : ℕ}
    (M : Fin (r+1) → σ → k) (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (hM : Function.Injective ((Ideal.Quotient.mkₐ k p).comp (projectionPullback M)))
    (j : Fin (r+1)) :
    let b := fun i ↦ MvPolynomial.aeval (residueCoordinates p) (projectionLinearForm M i)
    b j ≠ 0 ∧ Function.Injective
      (MvPolynomial.aeval (R := k) (fun i ↦ b (j.succAbove i) / b j)) := by
  intro b
  have he (P : MvPolynomial (Fin (r+1)) k) :
      MvPolynomial.aeval b P = MvPolynomial.aeval (residueCoordinates p) (projectionPullback M P) :=
    by simpa [b,projectionLinearForm] using (projectionPullback_eval M (residueCoordinates p) P).symm
  have hI : Function.Injective (MvPolynomial.aeval (R := k) b) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P hP
    rw [he, aeval_residueCoordinates, Ideal.algebraMap_residueField_eq_zero] at hP
    exact hM (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hP)
  have hj : b j ≠ 0 := by
    intro h
    exact X_ne_zero j (hI (by simpa using h))
  refine ⟨hj,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro Q hQ
  obtain ⟨P,hP,hQP⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq j (p := Q) le_rfl
  have hzero := (aeval_projectiveBlock_eq_zero_iff j hP b hj).mpr (hQP.symm ▸ hQ)
  have hz : P = 0 := hI (by simpa using hzero)
  simpa [hz] using hQP.symm

/-- A parameter equation vanishing at a point of the chart pulls back to
an actual proper homogeneous cut of the selected component. -/
theorem exists_proper_projective_cut_of_parameterChart
    {k σ F : Type*} [Field k] [NumberField k] [Fintype σ] [Nonempty σ]
    [Field F] [Algebra k F] {r : ℕ}
    (B : ℕ) (M : Fin (r+1) → σ → ℕ) (hM : ∀ i j, M i j ≤ B)
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (hN : Function.Injective ((Ideal.Quotient.mkₐ k p).comp
      (projectionPullback (fun i j ↦ (M i j : k)))))
    (j : Fin (r+1)) (y : σ → F)
    (Q : MvPolynomial (Fin r) k) (hQ : Q ≠ 0) :
    let b := fun i ↦ MvPolynomial.aeval y (projectionLinearForm (fun i j ↦ (M i j : k)) i)
    b j ≠ 0 →
    MvPolynomial.aeval (fun i ↦ b (j.succAbove i) / b j) Q = 0 →
    ∃ T : MvPolynomial σ k,
      T.IsHomogeneous Q.totalDegree ∧ T.totalDegree = Q.totalDegree ∧
        T ∉ p ∧ MvPolynomial.aeval y T = 0 ∧
        T.logHeight ≤ Q.logHeight + Q.totalDegree *
          ((Fintype.card (Fin (r+1) × σ) : ℝ) * totalWeight k * Real.log (B+1) +
            totalWeight k * ((Fintype.card (Fin (r+1)) : ℝ) * Real.log 2 +
              Real.log (Fintype.card σ))) := by
  classical
  intro b hb hQy
  let A (i : Fin (r+1)) (j : σ) : k := M i j
  obtain ⟨P,hP,_,hPH,hPQ⟩ := exists_projectiveBlock_homogeneous_equation j Q hQ
  have hP₀ : P ≠ 0 := fun h ↦ hQ (by simpa [h] using hPQ.symm)
  let T := projectionPullback A P
  have hTp : T ∉ p := by
    intro ht
    apply hP₀
    apply hN
    simpa [A,T] using Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hT₀ : T ≠ 0 := fun h ↦ hTp (h ▸ p.zero_mem)
  have hT := projectionPullback_homogeneous A hP
  have hAy : MvPolynomial.aeval y T = MvPolynomial.aeval b P :=
    by simpa [T,b,A,projectionLinearForm] using projectionPullback_eval A y P
  have hAz : (fun ij : Fin (r+1) × σ ↦ A ij.1 ij.2) ≠ 0 := by
    intro h
    apply hb
    have hz (i : σ) : A j i = 0 := congrFun h (j,i)
    change MvPolynomial.aeval y (projectionLinearForm A j) = 0
    simp [projectionLinearForm,hz]
  have hAH : Height.logHeight (fun ij : Fin (r+1) × σ ↦ A ij.1 ij.2) ≤ _ :=
    (Height.logHeight_le_logHeightAff _).trans
      (logHeightAff_nat_row_le (k := k) (fun ij : Fin (r+1) × σ ↦ M ij.1 ij.2) B
        (fun ij ↦ hM ij.1 ij.2))
  refine ⟨T,hT,hT.totalDegree hT₀,hTp,hAy.trans ?_,?_⟩
  · exact (aeval_projectiveBlock_eq_zero_iff j hP b hb).mpr (hPQ.symm ▸ hQy)
  · apply (logHeight_projectionPullback_le_degree A hAz hP₀ hP).trans
    rw [hPH]
    gcongr

end GonalityDensity

#print axioms GonalityDensity.parameterChart_aeval_injective
#print axioms GonalityDensity.exists_proper_projective_cut_of_parameterChart
