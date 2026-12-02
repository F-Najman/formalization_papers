import DensityMordellLangProjectiveHilbert
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Leading section coefficient on a Cartier hyperplane

The section polynomial on an actual Cartier cut is the first
difference of the ambient Euler polynomial. Its top coefficient is the
ambient top coefficient multiplied by the dimension bound.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

open Polynomial in
theorem natDegree_backwardDifference_le {R : Type*} [CommRing R] (Q : Polynomial R) (d : ℕ)
    (hQ : Q.natDegree ≤ d + 1) : (Q - Q.taylor (-1)).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hJ : d + 1 ≤ j := by omega
  have hQT : Q.natDegree ≤ j := hQ.trans hJ
  rw [coeff_sub, taylor_coeff]
  have hDeg : (hasseDeriv j Q).natDegree ≤ 0 :=
    (natDegree_hasseDeriv_le _ _).trans (Nat.sub_eq_zero_of_le hQT).le
  rw [eq_C_of_natDegree_le_zero hDeg, eval_C, hasseDeriv_coeff]
  simp

open Polynomial in
theorem coeff_backwardDifference {R : Type*} [CommRing R] (Q : Polynomial R) (d : ℕ)
    (hQ : Q.natDegree ≤ d + 1) : (Q - Q.taylor (-1)).coeff d = (d + 1 : R) * Q.coeff (d + 1) := by
  rw [coeff_sub, taylor_coeff]
  have hDeg : (hasseDeriv d Q).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le _ _).trans (by omega)
  rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one,
    hasseDeriv_coeff, hasseDeriv_coeff, zero_add, Nat.choose_self, add_comm 1 d,
    Nat.choose_succ_self_right]
  push_cast
  ring

section Projective

universe u

variable {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {N : ℕ}

local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))

set_option backward.isDefEq.respectTransparency false in
/-- The same Euler polynomial works for every Cartier ideal in the
inverse twisting class. The accompanying section comparison is eventual
by projective Serre vanishing for each cut. -/
theorem exists_projectiveTwist_cartierSectionPolynomial
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver (Spec (.of k))]
    (d : ℕ) (hd : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    let C := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ d + 1 ∧
      (∀ m : ℤ, Q.eval (m : ℚ) = (LineBundleClass.eulerCharBelow k (C ^ m) (N + 1) : ℚ)) ∧
      ∀ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
        LineBundleClass.mk hI.toInvertibleSheaf = C⁻¹ →
        ∃ H : Polynomial ℚ, H.natDegree ≤ d ∧
          H.coeff d = (d + 1 : ℚ) * Q.coeff (d + 1) ∧
          ∃ m₀ : ℤ, ∀ m ≥ m₀, H.eval (m : ℚ) =
            (lineBundleSectionFinrank k ((LineBundleClass.pullback I.subschemeι C) ^ m) : ℚ) := by
  let C := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
  obtain ⟨Q, hQ, hEval⟩ := exists_projectiveTwist_eulerPolynomial e (d + 1) hd
  refine ⟨Q, hQ, hEval, fun I hI hClass => ?_⟩
  change LineBundleClass.mk hI.toInvertibleSheaf = C⁻¹ at hClass
  let e' := I.subschemeι ≫ e
  have hE' : IsClosedImmersion e' := inferInstanceAs (IsClosedImmersion (I.subschemeι ≫ e))
  obtain ⟨m₀, hM⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_projective_twist e'
    (InvertibleSheaf.trivial I.subscheme)
  refine ⟨Q - Q.taylor (-1), natDegree_backwardDifference_le Q d hQ,
    coeff_backwardDifference Q d hQ, m₀, fun m hm => ?_⟩
  have hM' := hM m hm
  simp only [LineBundleClass.mk_trivial, one_mul, e', ← LineBundleClass.pullback_comp] at hM'
  have h := lineBundleEulerDifference_of_cartier e I hI (C ^ m)
  rw [hClass, ← zpow_sub_one, LineBundleClass.pullback_zpow] at h
  rw [Polynomial.eval_sub, Polynomial.taylor_eval, ← sub_eq_add_neg, ← Int.cast_one,
    ← Int.cast_sub, hEval, hEval]
  change ((LineBundleClass.eulerCharBelow k (C ^ m) (N + 1) : ℤ) : ℚ) -
    ((LineBundleClass.eulerCharBelow k (C ^ (m - 1)) (N + 1) : ℤ) : ℚ) = _
  rw [← Int.cast_sub, h, ← hM', Int.cast_natCast]

end Projective
end
end GonalityDensity

#print axioms GonalityDensity.natDegree_backwardDifference_le
#print axioms GonalityDensity.coeff_backwardDifference
#print axioms GonalityDensity.exists_projectiveTwist_cartierSectionPolynomial
