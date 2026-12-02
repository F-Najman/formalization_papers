import DensityMordellLangCartierHilbert
import DensityMordellLangEffectiveWeightedGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Polynomial

namespace GonalityDensity
universe u
noncomputable section

/-- A backward difference of step b multiplies the next coefficient by b(d+1). -/
theorem degree_coeff_backwardDifference_step (Q : Polynomial ℚ) (d b : ℕ)
    (hQ : Q.natDegree ≤ d + 1) :
    (Q - Q.taylor (-(b : ℚ))).natDegree ≤ d ∧
      (Q - Q.taylor (-(b : ℚ))).coeff d = (b : ℚ) * (d + 1) * Q.coeff (d + 1) := by
  constructor
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hJ : d + 1 ≤ j := by omega
    rw [coeff_sub, taylor_coeff]
    have hDeg : (hasseDeriv j Q).natDegree ≤ 0 :=
      (natDegree_hasseDeriv_le _ _).trans (Nat.sub_eq_zero_of_le (hQ.trans hJ)).le
    rw [eq_C_of_natDegree_le_zero hDeg, eval_C, hasseDeriv_coeff]
    simp
  · rw [coeff_sub, taylor_coeff]
    have hDeg : (hasseDeriv d Q).natDegree ≤ 1 :=
      (natDegree_hasseDeriv_le _ _).trans (by omega)
    rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one,
      hasseDeriv_coeff, hasseDeriv_coeff, zero_add, Nat.choose_self, add_comm 1 d,
      Nat.choose_succ_self_right]
    push_cast
    ring

variable {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {N : ℕ}
local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Hypersurface Bézout at the level of top Hilbert coefficients for the whole
scheme-theoretic effective Cartier cut in a power of the polarization. -/
theorem exists_hypersurface_eulerPolynomial_degree
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver (Spec (.of k))]
    (d b : ℕ) (hDim : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (L : LineBundleClass X) (hG : globallyGeneratedClass L)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hClass : LineBundleClass.mk hI.toInvertibleSheaf = (L ^ b)⁻¹) :
    ∃ (Q H : Polynomial ℚ), Q.natDegree ≤ d + 1 ∧ H.natDegree ≤ d ∧
      H.coeff d = (b : ℚ) * (d + 1) * Q.coeff (d + 1) ∧
      IsPowerEulerPolynomial (k := k) (N := N) L Q ∧
      IsPowerEulerPolynomial (k := k) (N := N) (LineBundleClass.pullback I.subschemeι L) H := by
  obtain ⟨Q, hQ, hEval⟩ :=
    exists_isPowerEulerPolynomial_globallyGenerated e (d + 1) hDim L hG
  obtain ⟨hHd, hCoeff⟩ := degree_coeff_backwardDifference_step Q d b hQ
  refine ⟨Q, Q - Q.taylor (-(b : ℚ)), hQ, hHd, hCoeff, hEval, ?_⟩
  intro m
  have hh := lineBundleEulerDifference_of_cartier e I hI (L ^ m)
  rw [hClass, ← zpow_natCast, ← zpow_sub, LineBundleClass.pullback_zpow] at hh
  rw [Polynomial.eval_sub, Polynomial.taylor_eval, ← sub_eq_add_neg, ← Int.cast_natCast,
    ← Int.cast_sub, hEval, hEval]
  exact_mod_cast hh

end
end GonalityDensity

#print axioms GonalityDensity.degree_coeff_backwardDifference_step
#print axioms GonalityDensity.exists_hypersurface_eulerPolynomial_degree
