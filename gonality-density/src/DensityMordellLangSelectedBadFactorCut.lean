import DensityMordellLangSelectedFactorCharts

open MvPolynomial Finset

namespace GonalityDensity

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A bad derivative chart gives a proper original-factor cut with the same
weighted degree and height budget as the good-chart product alternative. -/
theorem exists_weighted_cut_of_selectedFactorBad
    {k : Type u} [Field k] [NumberField k] {κ : Type*} [Fintype κ]
    {α : κ → Type u}
    (I : ∀ i, HomogeneousIdeal (homogeneousSubmodule (α i) k))
    (x : ∀ i, α i → k) (B : κ → ℕ) (C hCut : κ → ℝ)
    (hCut₀ : ∀ i, 0 ≤ hCut i) (a : κ → ℕ)
    (K : ℝ) (hK : 0 ≤ K) (hB : ∀ i, (B i : ℝ)+1 ≤ K) (hC : ∀ i, C i ≤ K)
    (hBad : ∃ i, SelectedFactorBad (I i) (x i) (hCut i) (B i) (C i)) :
    ∃ (i : κ) (T : MvPolynomial (α i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ (I i).toIdeal ∧ aeval (x i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ K ∧
      (a i : ℝ)^2*T.logHeight ≤ K*(∑ j, (a j : ℝ)^2*(1+hCut j)) := by
  classical
  obtain ⟨i,T,d,Z,j,hd,_,hT,hTD,hTH,_,_,_,hn,hx⟩ := hBad
  have hnz : T ≠ 0 := fun h => hn (h ▸ Ideal.zero_mem _)
  have he := hT.totalDegree hnz
  refine ⟨i,T,he.symm ▸ hT,hn,hx,he.symm ▸ hd,?_,?_⟩
  · have hh : (T.totalDegree : ℝ) ≤ (B i : ℝ)+1 := by exact_mod_cast hTD
    exact hh.trans (hB i)
  · have hc (j : κ) : 0 ≤ 1+hCut j := by linarith [hCut₀ j]
    calc
      (a i : ℝ)^2*T.logHeight ≤ (a i : ℝ)^2*(C i*(1+hCut i)) :=
        mul_le_mul_of_nonneg_left hTH (sq_nonneg _)
      _ ≤ (a i : ℝ)^2*(K*(1+hCut i)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC i) (hc i)) (sq_nonneg _)
      _ = K*((a i : ℝ)^2*(1+hCut i)) := by ring
      _ ≤ K*(∑ j, (a j : ℝ)^2*(1+hCut j)) := mul_le_mul_of_nonneg_left
        (single_le_sum (fun j _ => mul_nonneg (sq_nonneg _) (hc j)) (mem_univ i)) hK

#print axioms exists_weighted_cut_of_selectedFactorBad

end GonalityDensity
