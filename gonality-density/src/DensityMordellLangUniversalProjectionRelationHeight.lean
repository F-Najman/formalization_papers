import DensityMordellLangEtaleImplicitInputHeight
import DensityMordellLangNormalFormRowHeight
import DensityMordellLangCriticalLayerMultiplicationHeight

/-! # Height after specializing universal polynomial relation entries -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Nat

variable {k α τ ι : Type*} [Field k] [NumberField k] [Finite α] [Fintype ι]

/-- A fixed finite family of polynomials in the projection parameters
and the varying cut coefficients has bounded parameter degrees after
specialization and a common affine coefficient bound linear in the
height of the substituted coefficient vector. -/
theorem exists_uniform_height_of_polynomialSpecialization
    (Z : ι → MvPolynomial τ (MvPolynomial α k)) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (x : α → k),
        (∀ i t, (map (eval x) (Z i)).degreeOf t ≤ (Z i).degreeOf t) ∧
        ∀ {U : Type*} [Finite U] (j : U → ι) (a : U → τ →₀ ℕ),
          Height.logHeightAff (fun u ↦ ((map (eval x) (Z (j u))).coeff (a u))) ≤
            C + D * Height.logHeightAff x := by
  classical
  let I := Σ i : ι, (Z i).support
  let P (i : I) := (Z i.1).coeff i.2.val
  let C := ∑ i : I, evaluationCoefficientHeightCost (P i)
  let D : ℝ := ∑ i : I, ((P i).support.card * (P i).totalDegree : ℕ)
  have hC : 0 ≤ C := by
    unfold C evaluationCoefficientHeightCost
    positivity
  have hD : 0 ≤ D := by positivity
  refine ⟨C,D,hC,hD,?_⟩
  intro x
  refine ⟨fun i t ↦ degreeOf_map_le _ _ _,?_⟩
  intro U _ j a
  let v (i : I) := eval x (P i)
  let z (u : U) := (map (eval x) (Z (j u))).coeff (a u)
  have hSource (u : U) : z u = 0 ∨ ∃ i : I, z u = v i := by
    dsimp only [z]
    rw [coeff_map]
    by_cases hz : (Z (j u)).coeff (a u) = 0
    · exact Or.inl (by rw [hz,map_zero])
    · exact Or.inr ⟨⟨j u,a u,mem_support_iff.mpr hz⟩,rfl⟩
  have hz (w : AbsoluteValue k ℝ) (u : U) : w (z u) ≤ max (⨆ i, w (v i)) 1 :=
    (coefficient_le_tupleSup w v (hSource u)).trans (le_max_left _ _)
  have hsub : Height.logHeightAff z ≤ Height.logHeightAff v := by
    have hh := logHeightAff_le_of_local_affineFactor_pow v z 1 le_rfl 1
      (fun w _ u ↦ by simpa only [one_mul,pow_one] using hz w u)
      (fun w u ↦ by simpa only [pow_one] using hz w.val u)
    simpa only [Real.log_one,mul_zero,zero_add,Nat.cast_one,one_mul] using hh
  refine hsub.trans ((Height.logHeightAff_le_sum_logHeight₁ v).trans ?_)
  have hSum := sum_le_sum (s := (univ : Finset I))
    (fun i _ ↦ logHeight₁_eval_le_fixed_affineHeight (P i) x)
  rw [sum_add_distrib, ← sum_mul] at hSum
  exact hSum

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_height_of_polynomialSpecialization
