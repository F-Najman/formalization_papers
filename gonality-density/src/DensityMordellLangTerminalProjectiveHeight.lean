import DensityMordellLangTerminalProjectivePoint
import DensityMordellLangManyEquationPointHeight

/-! # Projective height of a terminal rational point in the descent -/

namespace GonalityDensity

open MvPolynomial Finset Height TauCeti

/-- A rational point of a zero-dimensional homogeneous cut has projective
height bounded by the sum of the coefficient heights of its original
equations. Embedded components, multiplicities and redundant equations
are permitted. -/
theorem exists_height_bound_for_terminal_projective_point
    (k ι : Type*) [Field k] [NumberField k] [Fintype ι] (s D : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : ι → MvPolynomial (Fin (s+1)) k) (d : ι → ℕ),
      (∀ j, (f j).IsHomogeneous (d j)) → (∀ j, d j ≤ D) →
      (∀ p ∈ (Ideal.span (Set.range f)).minimalPrimes, (s : ℕ∞) ≤ p.height) →
      ∀ x : Fin (s+1) → k, x ≠ 0 → (∀ j, aeval x (f j) = 0) →
      Height.logHeight x ≤ B*(1 + ∑ j, (f j).logHeight) := by
  classical
  obtain ⟨C,hC,h⟩ := exists_height_bound_for_isolated_affine_point_many_equations k ι s D
  refine ⟨(s:ℝ)*C,by positivity,?_⟩
  intro f d hf hd hdim x hx hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hi₀ : x i ≠ 0 := hi
  let y (j : Fin s) := x (i.succAbove j) / x i
  have hvan (j : ι) : aeval y (dehomogenize i (f j)) = 0 :=
    (aeval_projectiveBlock_eq_zero_iff i (hf j) x hi₀).mp (hv j)
  have hp := evaluation_minimalPrime_of_terminal_projective_cut f d hf hdim i y hvan
  have he := h (fun j ↦ dehomogenize i (f j)) (fun j ↦
    (totalDegree_dehomogenize_le i _).trans ((hf j).totalDegree_le.trans (hd j))) y hp
  simp only [logHeight_dehomogenize_of_isHomogeneous i (hf _)] at he
  let z (j : Fin (s+1)) := x j / x i
  have hz : z = (x i)⁻¹ • x := by ext j; simp [z,div_eq_inv_mul]
  have hxz : Height.logHeight z = Height.logHeight x := by
    rw [hz,Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
  rw [← hxz]
  refine ((Height.logHeight_le_logHeightAff _).trans (Height.logHeightAff_le_sum_logHeight₁ z)).trans ?_
  rw [Fin.sum_univ_succAbove _ i]
  have hzi : z i = 1 := div_self hi₀
  rw [hzi,logHeight₁_one,zero_add]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin s)))
    (g := fun _ ↦ C*(1+∑ j, (f j).logHeight)) (fun j _ ↦ he j)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hsum

end GonalityDensity

#print axioms GonalityDensity.exists_height_bound_for_terminal_projective_point
