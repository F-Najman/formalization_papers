import IgusaLevelThreeGonality
import Mathlib.Tactic.ComputeDegree

/-! # The j-degree of the Hesse parameter -/

open TauCeti Polynomial WeierstrassCurve
open scoped IntermediateField

namespace IgusaHesseJ

noncomputable section

variable (K : Type) [Field K]

/-- Numerator of the j-invariant on the Hesse parameter line. -/
abbrev numerator : K[X] := C (27 : K) * X^3 * (X^3 + C (8 : K))^3

/-- Monic denominator of the j-invariant on the Hesse parameter line. -/
abbrev denominator : K[X] := (X^3 - 1)^3

/-- The j-invariant of the generic Hesse equation. -/
def rationalJ : RatFunc K :=
  algebraMap K[X] (RatFunc K) (numerator K) / algebraMap K[X] (RatFunc K) (denominator K)

private theorem twentySeven_ne_zero (h3 : (3 : K) ≠ 0) : (27 : K) ≠ 0 := by
  simpa only [show (3 : K) ^ 3 = 27 by norm_num] using pow_ne_zero 3 h3

theorem denominator_monic : (denominator K).Monic := by
  simpa only [C_1] using (monic_X_pow_sub_C (1 : K) (by decide : (3 : ℕ) ≠ 0)).pow 3

theorem numerator_natDegree (h3 : (3 : K) ≠ 0) : (numerator K).natDegree = 12 := by
  unfold numerator
  compute_degree!
  exact twentySeven_ne_zero K h3

theorem denominator_natDegree : (denominator K).natDegree = 9 := by
  unfold denominator
  compute_degree!

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem generic_elliptic (h3 : (3 : K) ≠ 0) :
    (levelThreeNormalForm (RatFunc.X : RatFunc K)).IsElliptic := by
  apply (isElliptic_levelThreeNormalForm_iff _).mpr
  have hn : (X^3-1 : K[X]) ≠ 0 := by
    simpa only [C_1] using X_pow_sub_C_ne_zero (R := K) (by decide : 0 < (3 : ℕ)) 1
  refine ⟨?_, ?_⟩
  · apply isUnit_iff_ne_zero.mpr
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr h3
  · apply isUnit_iff_ne_zero.mpr
    simpa only [map_sub, map_pow, map_one, map_zero, RatFunc.algebraMap_X] using
      (RatFunc.algebraMap_injective K).ne_iff.mpr hn

omit [IsAlgClosed K] in
theorem normalForm_j_eq_rationalJ (h3 : (3 : K) ≠ 0) :
    letI := generic_elliptic K h3
    (levelThreeNormalForm (RatFunc.X : RatFunc K)).j = rationalJ K := by
  rw [levelThreeNormalForm_j]
  simp only [rationalJ, numerator, denominator, map_mul, map_pow, map_add, map_sub, map_one,
    RatFunc.algebraMap_X, map_ofNat]

theorem coprime (h3 : (3 : K) ≠ 0) : IsCoprime (numerator K) (denominator K) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro x
  apply or_iff_not_imp_right.mpr
  intro hx
  have h : x^3 = 1 := by
    simpa [denominator, sub_eq_zero] using not_ne_iff.mp hx
  have h9 : (9 : K) ≠ 0 := by
    simpa only [show (3 : K)^2 = 9 by norm_num] using pow_ne_zero 2 h3
  simp only [numerator, map_mul, map_pow, map_add, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, aeval_X, h, mul_one]
  rw [show (1 : K) + 8 = 9 by norm_num]
  exact mul_ne_zero (twentySeven_ne_zero K h3) (pow_ne_zero _ h9)

/-- The Hesse rational j-function has degree twelve in every characteristic other than three. -/
theorem rationalJ_degree (h3 : (3 : K) ≠ 0) :
    Module.finrank K⟮rationalJ K⟯ (RatFunc K) = 12 := by
  classical
  have hG : gcd (numerator K) (denominator K) = 1 := by
    rw [← normalize_gcd, normalize_eq_one, gcd_isUnit_iff_isRelPrime]
    exact (coprime K h3).isRelPrime
  rw [RatFunc.finrank_eq_max_natDegree, rationalJ, RatFunc.num_div,
    RatFunc.denom_div _ (denominator_monic K).ne_zero,
    hG, EuclideanDomain.div_one, EuclideanDomain.div_one, (denominator_monic K).leadingCoeff,
    inv_one, C_1, one_mul, one_mul, numerator_natDegree K h3, denominator_natDegree K]
  decide

#print axioms normalForm_j_eq_rationalJ
#print axioms rationalJ_degree

end

end IgusaHesseJ
