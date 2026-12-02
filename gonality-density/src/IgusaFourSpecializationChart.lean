import IgusaLevelFourParameter
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # The smooth affine chart of the Legendre conic -/

open Polynomial TauCeti
open scoped nonZeroDivisors

namespace IgusaLevelFour
noncomputable section

variable (K : Type) [Field K]

/-- The excluded affine parameters are zero and the fourth roots of unity. -/
def conicOpenPolynomial : K[X] := X * (X ^ 4 - 1)

/-- The coordinate ring of the smooth affine conic parameter chart. -/
abbrev ConicOpenRing := Localization.Away (conicOpenPolynomial K)

theorem conicOpenPolynomial_ne_zero : conicOpenPolynomial K ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  intro h
  have he := congrArg (Polynomial.eval (0 : K)) h
  simp at he

instance conicOpenRing_domain : IsDomain (ConicOpenRing K) :=
  IsLocalization.Away.isDomain _ (conicOpenPolynomial_ne_zero K)

instance conicOpenRing_normal : IsIntegrallyClosed (ConicOpenRing K) :=
  isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (conicOpenPolynomial K))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (conicOpenPolynomial_ne_zero K))

/-- The inclusion of the conic chart into its field of rational functions. -/
def conicOpenToRatFunc : ConicOpenRing K →+* RatFunc K :=
  IsLocalization.Away.lift (conicOpenPolynomial K) (g := algebraMap K[X] (RatFunc K))
    (isUnit_iff_ne_zero.mpr (fun h ↦ conicOpenPolynomial_ne_zero K
      ((IsFractionRing.injective K[X] (RatFunc K)) (h.trans (map_zero _).symm))))

@[simp]
theorem conicOpenToRatFunc_algebraMap (f : K[X]) :
    conicOpenToRatFunc K (algebraMap K[X] (ConicOpenRing K) f) =
      algebraMap K[X] (RatFunc K) f :=
  IsLocalization.Away.lift_eq _ _ _

instance conicOpenRatFuncAlgebra : Algebra (ConicOpenRing K) (RatFunc K) :=
  (conicOpenToRatFunc K).toAlgebra

instance conicOpenRatFuncTower : IsScalarTower K[X] (ConicOpenRing K) (RatFunc K) :=
  IsScalarTower.of_algebraMap_eq fun f ↦ (conicOpenToRatFunc_algebraMap K f).symm

instance conicOpenRatFuncFractionRing : IsFractionRing (ConicOpenRing K) (RatFunc K) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (conicOpenPolynomial K)) _ _

theorem conicOpenToRatFunc_injective : Function.Injective (conicOpenToRatFunc K) :=
  IsFractionRing.injective (ConicOpenRing K) (RatFunc K)

private abbrev variableOnChart : ConicOpenRing K := algebraMap K[X] (ConicOpenRing K) X

private def inverseDenominator : ConicOpenRing K :=
  algebraMap K[X] (ConicOpenRing K) (X * (X ^ 2 - 1)) *
    IsLocalization.Away.invSelf (conicOpenPolynomial K)

private theorem denominator_mul_inverse :
    (1 + (variableOnChart K)^2) * inverseDenominator K = 1 := by
  let a := algebraMap K[X] (ConicOpenRing K)
  change (1 + (a X)^2) * (a (X * (X^2-1)) * _) = 1
  rw [← mul_assoc, ← map_pow, ← map_one a, ← map_add, ← map_mul,
    show (1 + X^2) * (X * (X^2-1)) = conicOpenPolynomial K by unfold conicOpenPolynomial; ring]
  rw [map_one]
  exact IsLocalization.Away.mul_invSelf (S := ConicOpenRing K) (conicOpenPolynomial K)

/-- The regular Legendre parameter `(2t/(1+t²))²` on the smooth chart. -/
def conicOpenParameter : ConicOpenRing K :=
  (2 * variableOnChart K * inverseDenominator K)^2

private theorem isUnit_variable : IsUnit (variableOnChart K) :=
  IsLocalization.Away.isUnit_of_dvd (conicOpenPolynomial K) ⟨X^4-1, rfl⟩

private theorem isUnit_complement : IsUnit (1 - (variableOnChart K)^2) := by
  rw [← map_pow, ← map_one (algebraMap K[X] (ConicOpenRing K)), ← map_sub]
  exact IsLocalization.Away.isUnit_of_dvd (conicOpenPolynomial K)
    ⟨-(X * (1+X^2)), by unfold conicOpenPolynomial; ring⟩

instance ellipticConicOpen [NeZero (2 : K)] :
    (scaledLegendre 1 (conicOpenParameter K)).IsElliptic := by
  let t := variableOnChart K
  let d := inverseDenominator K
  have hd : IsUnit d :=
    IsUnit.of_mul_eq_one _ (mul_comm d _ ▸ denominator_mul_inverse K)
  have h2 : IsUnit (2 : ConicOpenRing K) := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map
      (algebraMap K (ConicOpenRing K)))
  have ht : (2*t*d)^2 + ((1-t^2)*d)^2 = 1 := by
    calc
      _ = ((1+t^2)*d)^2 := by ring
      _ = 1 := by change ((1+(variableOnChart K)^2)*inverseDenominator K)^2 = 1; simp [denominator_mul_inverse]
  have hdiff : conicOpenParameter K - 1 = -(((1-t^2)*d)^2) := by
    unfold conicOpenParameter
    linear_combination ht
  apply (isElliptic_scaledLegendre_iff _ _).mpr
  rw [mul_one, hdiff]
  exact (h2.mul ((h2.mul (isUnit_variable K)).mul hd |>.pow 2)).mul
    (((isUnit_complement K).mul hd).pow 2).neg

/-- The parameter formula after any map from the smooth chart into a field. -/
theorem conicOpenParameter_map {F : Type*} [Field F] (f : ConicOpenRing K →+* F) :
    f (conicOpenParameter K) =
      (2 * f (variableOnChart K) / (1 + f (variableOnChart K)^2))^2 := by
  have h := congrArg f (denominator_mul_inverse K)
  simp only [map_mul, map_add, map_one, map_pow] at h
  have hinv : f (inverseDenominator K) = (1 + f (variableOnChart K)^2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)
  simp only [conicOpenParameter, map_pow, map_mul, map_ofNat, hinv, div_eq_mul_inv]

@[simp]
theorem conicOpenToRatFunc_parameter :
    conicOpenToRatFunc K (conicOpenParameter K) = conicParameter K := by
  rw [conicOpenParameter_map, variableOnChart, conicOpenToRatFunc_algebraMap,
    RatFunc.algebraMap_X, conicParameter]

private theorem j_eq_of_eq {F : Type*} [Field F] {W W' : WeierstrassCurve F}
    [W.IsElliptic] [W'.IsElliptic] (h : W = W') : W.j = W'.j := by
  subst W'
  rfl

@[simp]
theorem conicOpenToRatFunc_j [NeZero (2 : K)] :
    conicOpenToRatFunc K (scaledLegendre 1 (conicOpenParameter K)).j =
      (scaledLegendre 1 (conicParameter K)).j := by
  rw [← WeierstrassCurve.map_j]
  apply j_eq_of_eq
  simp

#print axioms conicOpenToRatFunc_injective
#print axioms ellipticConicOpen
#print axioms conicOpenToRatFunc_parameter
#print axioms conicOpenToRatFunc_j

end
end IgusaLevelFour
