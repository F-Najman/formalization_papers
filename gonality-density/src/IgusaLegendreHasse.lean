import IgusaHasseCoordinate
import IgusaLegendreBinomial
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential

/-! # The Hasse invariant of the Legendre equation

With x = 1/s² and y = −1/(s³u), the formal coordinate is q = su and
the invariant differential pulls back to u ds. Here u has constant term one
and u² (1−s²)(1−λs²) = 1.
-/

open TauCeti PowerSeries WeierstrassCurve
open scoped PowerSeries
namespace IgusaLegendreHasse
noncomputable section
variable {K : Type*} [Field K]

def radicand (l : K) : K⟦X⟧ := (1-X^2)*(1-C l*X^2)

theorem exists_inverse_sqrt (l : K) (h2 : (2 : K) ≠ 0) :
    ∃ u : K⟦X⟧, u^2 * radicand l = 1 ∧ constantCoeff u = 1 := by
  have hc : constantCoeff (radicand l) = 1 := by simp [radicand]
  obtain ⟨u, h, h0⟩ := exists_pow_eq_of_constantCoeff_eq_pow (n := 2) (by simpa using h2)
    (u := (radicand l)⁻¹) (c := (1:K)) one_ne_zero (by simp [hc, constantCoeff_inv])
  exact ⟨u, by rw [h, mul_comm, PowerSeries.mul_inv_cancel _ (by simp [hc])], h0⟩

/-- The pullback of the actual formal group differential in the square-root coordinate. -/
theorem pullback (l : K) (h2 : (2 : K) ≠ 0) (u : K⟦X⟧)
    (hu : u^2 * radicand l = 1) :
    subst (X*u) (legendre l).formalGroup.invariantDifferential * derivative (X*u) = u := by
  let q : K⟦X⟧ := X*u
  let v : K⟦X⟧ := X^3*u
  have hq0 : constantCoeff q = 0 := by simp [q]
  have hq := HasSubst.of_constantCoeff_zero' hq0
  have hw : v = subst q (legendre l).formalW := by
    apply eq_subst_formalW_of_wEquation _ hq0 (by simp [v])
    rw [wEquationRHS_def]
    simp only [legendre, map_zero, map_neg, map_add, map_one, zero_mul, add_zero, q, v]
    change X^3*u = (X*u)^3 + -(1+C l)*(X*u)^2*(X^3*u) + C l*(X*u)*(X^3*u)^2
    dsimp [radicand] at hu
    linear_combination -(X^3*u)*hu
  have hd : subst q (legendre l).formalInvariantDifferentialDenom =
      1 + (1+C l)*q^2 - 2*C l*q*v := by
    rw [subst_formalInvariantDifferentialDenom _ hq, ← hw]
    simp [legendre, PowerSeries.smul_eq_C_mul, show C (2 : K) = (2 : K⟦X⟧) by exact map_ofNat _ _]
    ring
  have hder := congrArg (derivative (R := K)) hu
  simp only [radicand, Derivation.leibniz, smul_eq_mul, derivative_pow, Nat.cast_ofNat,
    derivative_X, derivative_C, map_sub, derivative_one, Nat.reduceSub, pow_one] at hder
  have ht : (2 : K⟦X⟧) ≠ 0 := by
    intro he
    exact h2 (by simpa only [map_ofNat, map_zero] using congrArg (constantCoeff (R := K)) he)
  have hdu : derivative u = u^3*((1+C l)*X - 2*C l*X^3) := by
    apply mul_left_cancel₀ ht
    dsimp [radicand] at hu
    linear_combination u*hder - 2*(derivative u)*hu
  have hdq : derivative q = u * subst q (legendre l).formalInvariantDifferentialDenom := by
    rw [hd]
    simp only [q, v, Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, hdu]
    ring
  have hone := congrArg (substAlgHom (R := K) hq)
    (legendre l).invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom
  rw [map_mul, map_one, coe_substAlgHom] at hone
  change subst q _ * derivative q = _
  rw [hdq, mul_left_comm, hone, mul_one]

/-- The formal-group Hasse invariant of the Legendre equation in every odd
characteristic, with the sign for the convention y² = x(x−1)(x−λ). -/
theorem hasse_eq_binomial (l : K) {p m : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*m+1) (h2 : (2 : K) ≠ 0) :
    coeff (p-1) (legendre l).formalGroup.invariantDifferential =
      (-1 : K)^m * ∑ i ∈ Finset.range (m+1), (m.choose i : K)^2 * l^i := by
  obtain ⟨u, h, h0⟩ := exists_inverse_sqrt l h2
  rw [← IgusaHasseCoordinate.coeff_pullback p _ u h0, pullback l h2 u h,
    IgusaLegendreBinomial.coeff_pred_eq_coeff_pow_of_sq_mul_eq_one hp _ u h h0,
    show p-1 = 2*m by omega]
  exact IgusaLegendreBinomial.coeff_two_mul_pow l m

end
end IgusaLegendreHasse
