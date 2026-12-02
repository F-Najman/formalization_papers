import IgusaLevelFourComponent
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots

/-! # Tate families with a rational point of exact order seven, eight, or nine

Use Kubert's Tate coefficients for the three levels. At level eight the equation is
scaled by powers of the parameter to keep the coefficients polynomial.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

namespace IgusaGammaOne

noncomputable section

variable {R : Type*} [CommRing R]

def scaledTate (t b c : R) : WeierstrassCurve R :=
  ⟨t-c, -b*t^2, -b*t^3, 0, 0⟩

/-- The order-seven Tate family. -/
def tateSeven (t : R) : WeierstrassCurve R := scaledTate 1 (t^3-t^2) (t^2-t)

/-- The integral polynomial model of the order-eight Tate family. -/
def tateEight (t : R) : WeierstrassCurve R := scaledTate t ((2*t-1)*(t-1)) ((2*t-1)*(t-1))

/-- The order-nine Tate family. -/
def tateNine (t : R) : WeierstrassCurve R := scaledTate 1 (t^2*(t-1)*(t^2-t+1)) (t^2*(t-1))

theorem tateSeven_discriminant (t : R) :
    (tateSeven t).Δ = t^7*(t-1)^7*(t^3-8*t^2+5*t+1) := by
  simp only [tateSeven, scaledTate, Δ, b₂, b₄, b₆, b₈]
  ring

theorem tateEight_discriminant (t : R) :
    (tateEight t).Δ = t^8*(t-1)^8*(2*t-1)^4*(8*t^2-8*t+1) := by
  simp only [tateEight, scaledTate, Δ, b₂, b₄, b₆, b₈]
  ring

theorem tateNine_discriminant (t : R) :
    (tateNine t).Δ = t^9*(t-1)^9*(t^2-t+1)^3*(t^3-6*t^2+3*t+1) := by
  simp only [tateNine, scaledTate, Δ, b₂, b₄, b₆, b₈]
  ring

private theorem eval_prePsi₄ (W : WeierstrassCurve R) :
    W.preΨ₄.eval 0 = W.b₄*W.b₈-W.b₆^2 := by simp [preΨ₄]

private theorem eval_prePsi₅ (W : WeierstrassCurve R) :
    (W.preΨ 5).eval 0 = W.preΨ₄.eval 0 * W.b₆^2 - W.b₈^3 := by
  rw [show (5 : ℤ) = 2*2+1 by decide, preΨ_odd]
  norm_num [preΨ_four, preΨ_three, preΨ_two, preΨ_one, Ψ₃, Ψ₂Sq]

private theorem eval_prePsi₆ (W : WeierstrassCurve R) :
    (W.preΨ 6).eval 0 = W.b₈*(W.preΨ 5).eval 0 - W.b₈*(W.preΨ₄.eval 0)^2 := by
  rw [show (6 : ℤ) = 2*3 by decide, preΨ_even]
  norm_num [preΨ_four, preΨ_three, preΨ_two, Ψ₃]

private theorem eval_prePsi₇ (W : WeierstrassCurve R) :
    (W.preΨ 7).eval 0 = (W.preΨ 5).eval 0 * W.b₈^3 - (W.preΨ₄.eval 0)^3*W.b₆^2 := by
  rw [show (7 : ℤ) = 2*3+1 by decide, preΨ_odd]
  norm_num [preΨ_four, preΨ_three, preΨ_two, Ψ₃, Ψ₂Sq]

private theorem eval_prePsi₈ (W : WeierstrassCurve R) :
    (W.preΨ 8).eval 0 = W.b₈^2*W.preΨ₄.eval 0*(W.preΨ 6).eval 0 -
      W.preΨ₄.eval 0*((W.preΨ 5).eval 0)^2 := by
  rw [show (8 : ℤ) = 2*4 by decide, preΨ_even]
  norm_num [preΨ_four, preΨ_three, preΨ_two, Ψ₃]

private theorem eval_prePsi₉ (W : WeierstrassCurve R) :
    (W.preΨ 9).eval 0 = (W.preΨ 6).eval 0 * (W.preΨ₄.eval 0)^3 * W.b₆^2 -
      W.b₈*((W.preΨ 5).eval 0)^3 := by
  rw [show (9 : ℤ) = 2*4+1 by decide, preΨ_odd]
  norm_num [preΨ_four, preΨ_three, Ψ₃, Ψ₂Sq]

private theorem tateSeven_prePsi (t : R) : ((tateSeven t).preΨ 7).eval 0 = 0 := by
  simp only [eval_prePsi₇, eval_prePsi₅, eval_prePsi₄, tateSeven, scaledTate, b₄, b₆, b₈]
  ring

private theorem tateEight_prePsi (t : R) : ((tateEight t).preΨ 8).eval 0 = 0 := by
  simp only [eval_prePsi₈, eval_prePsi₆, eval_prePsi₅, eval_prePsi₄, tateEight, scaledTate, b₄, b₆, b₈]
  ring

private theorem tateNine_prePsi (t : R) : ((tateNine t).preΨ 9).eval 0 = 0 := by
  simp only [eval_prePsi₉, eval_prePsi₆, eval_prePsi₅, eval_prePsi₄, tateNine, scaledTate, b₄, b₆, b₈]
  ring

variable (K : Type*) [Field K]

private abbrev u : RatFunc K := RatFunc.X

private theorem eval_ne_zero {f : K[X]} {a : K} (h : f.eval a ≠ 0) : aeval (u K) f ≠ 0 := by
  have hf : f ≠ 0 := fun he ↦ h (by rw [he, eval_zero])
  simpa only [map_zero] using (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := K))).ne hf

private theorem u_sub_one_ne : u K - 1 ≠ 0 := by
  have H := eval_ne_zero K (f := X - 1) (a := 0) (by simp)
  simpa only [map_sub, map_one, aeval_X] using H

private theorem two_u_sub_one_ne : 2*u K - 1 ≠ 0 := by
  have H := eval_ne_zero K (f := 2*X - 1) (a := 0) (by simp)
  simpa only [map_sub, map_mul, map_ofNat, map_one, aeval_X] using H

private theorem u_sq_sub_add_ne : (u K)^2-u K+1 ≠ 0 := by
  have H := eval_ne_zero K (f := X^2-X+1) (a := 0) (by simp)
  simpa only [map_sub, map_add, map_one, map_pow, aeval_X] using H

instance tateSeven_elliptic : (tateSeven (u K)).IsElliptic := by
  constructor
  rw [tateSeven_discriminant, isUnit_iff_ne_zero]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ (u_sub_one_ne K))) ?_
  have H := eval_ne_zero K (f := X^3-8*X^2+5*X+1) (a := 0) (by simp)
  simpa only [map_sub, map_add, map_mul, map_ofNat, map_one, map_pow, aeval_X] using H

instance tateEight_elliptic : (tateEight (u K)).IsElliptic := by
  constructor
  rw [tateEight_discriminant, isUnit_iff_ne_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
    (pow_ne_zero _ (u_sub_one_ne K))) (pow_ne_zero _ (two_u_sub_one_ne K))) ?_
  have H := eval_ne_zero K (f := 8*X^2-8*X+1) (a := 0) (by simp)
  simpa only [map_sub, map_add, map_mul, map_ofNat, map_one, map_pow, aeval_X] using H

instance tateNine_elliptic : (tateNine (u K)).IsElliptic := by
  constructor
  rw [tateNine_discriminant, isUnit_iff_ne_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
    (pow_ne_zero _ (u_sub_one_ne K))) (pow_ne_zero _ (u_sq_sub_add_ne K))) ?_
  have H := eval_ne_zero K (f := X^3-6*X^2+3*X+1) (a := 0) (by simp)
  simpa only [map_sub, map_add, map_mul, map_ofNat, map_one, map_pow, aeval_X] using H

private theorem point_nonsingular {W : WeierstrassCurve (RatFunc K)} [W.IsElliptic]
    (h : W.a₆ = 0) : W.toAffine.Nonsingular 0 0 :=
  equation_iff_nonsingular.mp (by rw [Equation, evalEval_polynomial_zero, h, neg_zero])

/-- The origin in affine coordinates, as a group element of the corresponding elliptic curve. -/
def markedPoint {W : WeierstrassCurve (RatFunc K)} [W.IsElliptic] (h : W.a₆ = 0) : W.toAffine.Point :=
  .some 0 0 (point_nonsingular K h)

private theorem torsion_of_prePsi_zero {W : WeierstrassCurve (RatFunc K)} [W.IsElliptic]
    (h : W.a₆ = 0) (n : ℕ) (hΨ : (W.preΨ (n : ℤ)).eval 0 = 0) :
    n • markedPoint K h = 0 := by
  apply zsmul_fromAffine_eq_zero_iff.mp
  apply (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (point_nonsingular K h) (n : ℤ)).mp
  rw [ΨSq, eval_mul, eval_pow, hΨ, zero_pow (by decide : 2 ≠ 0), zero_mul]

private theorem order_eq_of_prime_power {G : Type*} [AddMonoid G] (P : G) {l e : ℕ}
    (hl : l.Prime) (h : l^e • P = 0) (hn : l^(e-1) • P ≠ 0) : addOrderOf P = l^e := by
  obtain ⟨i, hi, hP⟩ := (Nat.dvd_prime_pow hl).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  have heq : i = e := by
    by_contra hne
    apply hn
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hP ▸ pow_dvd_pow _ (by omega))
  simpa only [heq] using hP

/-- The rational point of level seven has exact order seven. -/
theorem tateSeven_order : addOrderOf (markedPoint K (W := tateSeven (u K)) rfl) = 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact addOrderOf_eq_prime (torsion_of_prePsi_zero K rfl 7 (tateSeven_prePsi (u K))) (Point.some_ne_zero _)

/-- The rational point of level eight has exact order eight. -/
theorem tateEight_order : addOrderOf (markedPoint K (W := tateEight (u K)) rfl) = 8 := by
  apply order_eq_of_prime_power _ (l := 2) (e := 3) Nat.prime_two
  · exact torsion_of_prePsi_zero K rfl 8 (tateEight_prePsi (u K))
  · intro h
    let W := tateEight (u K)
    have he := (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (point_nonsingular K rfl) 4).mpr
      (zsmul_fromAffine_eq_zero_iff.mpr h)
    rw [ΨSq_four, eval_mul, eval_pow, eval_prePsi₄] at he
    have H₄ : W.b₄*W.b₈-W.b₆^2 = -(u K)^11 * (u K-1)^5 * (2*u K-1)^5 := by
      simp only [W, tateEight, scaledTate, b₄, b₆, b₈]
      ring
    have H₂ : W.Ψ₂Sq.eval 0 = ((u K-1)*(2*u K-1)*(u K)^3)^2 := by
      simp [Ψ₂Sq, W, tateEight, scaledTate, b₆]
      ring
    rw [H₄,H₂] at he
    have h₀ : u K ≠ 0 := RatFunc.X_ne_zero
    have h₁ := u_sub_one_ne K
    have h₂ := two_u_sub_one_ne K
    exact (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h₀))
      (pow_ne_zero _ h₁)) (pow_ne_zero _ h₂)))
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero h₁ h₂) (pow_ne_zero _ h₀)))) he

/-- The rational point of level nine has exact order nine. -/
theorem tateNine_order : addOrderOf (markedPoint K (W := tateNine (u K)) rfl) = 9 := by
  apply order_eq_of_prime_power _ (l := 3) (e := 2) Nat.prime_three
  · exact torsion_of_prePsi_zero K rfl 9 (tateNine_prePsi (u K))
  · intro h
    let W := tateNine (u K)
    have he := (W.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd (by decide : ¬ Even (3 : ℤ))
      (point_nonsingular K rfl)).mpr (zsmul_fromAffine_eq_zero_iff.mpr h)
    have hb : ((u K)^2*(u K-1)*((u K)^2-u K+1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) (u_sub_one_ne K)) (u_sq_sub_add_ne K)
    have H : (W.preΨ 3).eval 0 = -((u K)^2*(u K-1)*((u K)^2-u K+1))^3 := by
      simp [preΨ_three, Ψ₃, W, tateNine, scaledTate, b₈]
      ring
    exact (neg_ne_zero.mpr (pow_ne_zero _ hb)) (H ▸ he)

end
end IgusaGammaOne
