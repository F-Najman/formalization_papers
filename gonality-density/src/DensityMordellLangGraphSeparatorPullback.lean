import DensityMordellLangGraphFibreEliminant
import DensityMordellLangSelectedSeparatorHomogenization
import DensityMordellLangFiniteLinearProjectionCut

open scoped TensorProduct

namespace GonalityDensity

open MvPolynomial Finset

/-- Substitution of the actual separating linear form and normalization
forms agrees with generic graph evaluation of the separator equation. -/
theorem graph_generic_separator_eval_eq_pullback
    {k σ ι : Type*} [Field k] [Fintype σ] {r : ℕ}
    (F : ι → MvPolynomial σ k) (B : Fin r → σ → k) (c : σ → ℕ)
    (P : MvPolynomial (Fin (r+1)) k) :
    let R := MvPolynomial (Fin r) k
    let K := FractionRing R
    let l := projectionLinearForm B
    let I := Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K := K) (projectionGraphCuts F l j)))
    let A := MvPolynomial σ K ⧸ I
    let t : A := ∑ j : σ, (c j : K) • Ideal.Quotient.mk I (MvPolynomial.X j)
    Ideal.Quotient.mk I (MvPolynomial.map (algebraMap k K)
      (projectionPullback (Fin.cases (fun j ↦ (c j : k)) B) P)) =
        Polynomial.aeval t (normVariableMap (K := K) P) := by
  classical
  intro R K l I A t
  let g : MvPolynomial σ k →ₐ[k] A :=
    ((Ideal.Quotient.mkₐ K I).restrictScalars k).comp
      (MvPolynomial.mapAlgHom ((Algebra.ofId k K) : k →ₐ[k] K))
  have hl (j : Fin r) : g (l j) = algebraMap R A (MvPolynomial.X j) := by
    have hh := Ideal.subset_span (Set.mem_range_self
      (f := fun i ↦ parameterFibreEquation (K := K) (projectionGraphCuts F l i)) (Sum.inr j))
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hh
    rw [graphCut_parameter, map_sub, sub_eq_zero] at hz
    exact hz
  have ht : g (projectionLinearForm (fun _ : Unit ↦ fun j ↦ (c j : k)) ()) = t := by
    unfold projectionLinearForm
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    have hgX : g (X j) = Ideal.Quotient.mk I (X j) := by
      change Ideal.Quotient.mk I (MvPolynomial.map (algebraMap k K) (X j)) = _
      rw [map_X]
    rw [hgX]
    change g (MvPolynomial.C (c j : k)) * Ideal.Quotient.mk I (MvPolynomial.X j) = _
    rw [show (MvPolynomial.C (c j : k)) = algebraMap k (MvPolynomial σ k) (c j) from rfl,
      g.commutes]
    rw [map_natCast]
    rw [← map_natCast (algebraMap K A)]
    exact (Algebra.smul_def (c j : K) (Ideal.Quotient.mk I (MvPolynomial.X j))).symm
  rw [aeval_normVariableMap_eq_aeval_coordinates]
  change ((g.comp (projectionPullback (Fin.cases (fun j ↦ (c j : k)) B))) P) = _
  apply AlgHom.congr_fun
  apply MvPolynomial.algHom_ext
  intro j
  change g ((MvPolynomial.aeval (projectionLinearForm (Fin.cases (fun j ↦ (c j : k)) B))) (X j)) =
    MvPolynomial.aeval (Fin.cases t (fun i ↦ algebraMap R A (X i))) (X j)
  rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  cases j using Fin.cases with
  | zero => exact ht
  | succ j => exact hl j

end GonalityDensity

#print axioms GonalityDensity.graph_generic_separator_eval_eq_pullback
