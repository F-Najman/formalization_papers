import IgusaFiveIdentities
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality

/-! # Two independent points killed by five on the rational Tate family -/

attribute [local instance] Classical.decEq

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace IgusaLevelFive

noncomputable section

variable {K : Type*} [Field K]

private abbrev t : RatFunc K := RatFunc.X

private theorem polynomial_eval_ne {q : K[X]} {a : K} (ha : q.eval a ≠ 0) :
    aeval (t (K := K)) q ≠ 0 := by
  have hq : q ≠ 0 := fun h ↦ ha (by rw [h, eval_zero])
  simpa only [map_zero] using (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := K))).ne hq

private theorem t_add_const_ne (a : K) : t + RatFunc.C a ≠ 0 := by
  have H := polynomial_eval_ne (q := X + C a) (a := 1-a) (by simp)
  simpa only [map_add, aeval_C, aeval_X, RatFunc.algebraMap_eq_C] using H

private theorem t_sub_const_ne (a : K) : t - RatFunc.C a ≠ 0 := by
  simpa only [map_neg, sub_eq_add_neg] using t_add_const_ne (-a)

private theorem D_ne : parameterDenominator (t (K := K)) ≠ 0 := by
  have H := polynomial_eval_ne (q := (X : K[X]) ^ 5 + 1) (a := 0) (by simp)
  simpa only [parameterDenominator, map_add, map_one, map_pow, aeval_X] using H

private abbrev s (z : K) := z ^ 2 + z ^ 3
private abbrev c : K →+* RatFunc K := RatFunc.C

private theorem period_quadratic (z : K) (h : z^4+z^3+z^2+z+1=0) : s z ^ 2 + s z - 1 = 0 := by
  change (z^2+z^3)^2 + (z^2+z^3) - 1 = 0
  linear_combination (z^2+z-1)*h

private theorem period_ne_zero (z : K) (h : s z ^ 2 + s z - 1 = 0) : s z ≠ 0 := by
  intro hz
  rw [hz] at h
  simp at h

private theorem period_separation (z : K) (h : s z ^ 2+s z-1=0) (h5 : (5 : K) ≠ 0) :
    1+2*s z ≠ 0 := by
  have hh : (1+2*s z)^2 = 5 := by linear_combination 4*h
  exact fun H ↦ h5 (by rw [← hh, H, zero_pow (by decide : 2 ≠ 0)])

def tateB (z : K) : RatFunc K := tateParameter (-8 - 5*s z) (5*s z-3)

private theorem tateB_def (z : K) : tateB z = parameterNumerator (c (s z)) t / parameterDenominator t := by
  simp only [tateB, tateParameter, parameterNumerator, parameterDenominator,
    map_sub, map_mul, map_neg, map_ofNat]
  ring

theorem tateB_transcendental (z : K) (h : z^4+z^3+z^2+z+1=0) (h5 : (5 : K) ≠ 0) :
    Transcendental K (tateB z) := by
  apply tateParameter_transcendental
  intro H
  have H₀ : (5 : K)*(1+2*s z)=0 := by linear_combination -H
  exact (mul_ne_zero h5 (period_separation z (period_quadratic z h) h5)) H₀

private theorem V_ne (z : K) : ratioDenominator (c (s z)) t ≠ 0 := by
  have h : t + c (s z) - 1 = t + c (s z-1) := by simp [sub_eq_add_neg, add_assoc]
  simpa only [ratioDenominator, h, map_one] using mul_ne_zero (t_add_const_ne (1 : K))
    (t_add_const_ne (s z - 1))

private theorem wDen_ne (z : K) : ordinateDenominator (c z) t ≠ 0 := by
  simpa only [ordinateDenominator, ← map_pow c, ← map_mul c, ← map_add c, ← map_one c] using
    mul_ne_zero (t_add_const_ne (z^4)) (t_sub_const_ne (z^3*(1+z)^2))

private def r₁ (z : K) : RatFunc K := ratioNumerator (c (s z)) t / ratioDenominator (c (s z)) t
private def r₂ (z : K) : RatFunc K := doubleRatioNumerator (c (s z)) t / ratioDenominator (c (s z)) t
private def w (z : K) : RatFunc K := ordinateNumerator (c z) t / ordinateDenominator (c z) t
private abbrev x₁ (z : K) : RatFunc K := tateB z * r₁ z
private abbrev x₂ (z : K) : RatFunc K := tateB z * r₂ z
private def y₁ (z : K) : RatFunc K := (x₁ z)^2 * w z

private theorem curve_ratio_of_homogeneous {F : Type*} [Field F] {B D U V A C : F}
    (hD : D ≠ 0) (hV : V ≠ 0) (hC : C ≠ 0)
    (H : B*U^2*A^2 + (D+B)*U*A*V*C + D*A*V^2*C = D*U*V*C^2 + D*V^2*C^2) :
    (B/D) * (U/V)^2 * (A/C)^2 + (1+B/D)*(U/V)*(A/C) + A/C = U/V+1 := by
  field_simp [hD,hV,hC]
  linear_combination H

private theorem normalized_equation (z : K) (hz : z^4+z^3+z^2+z+1=0) :
    tateB z * (r₁ z)^2 * (w z)^2 + (1+tateB z)*r₁ z*w z + w z = r₁ z + 1 := by
  have hz' : (c z)^4+(c z)^3+(c z)^2+c z+1=0 := by
    simpa only [map_add, map_one, map_pow, map_zero] using congrArg (c (K := K)) hz
  have hs : (c z)^2+(c z)^3 = c (s z) := by rw [map_add, map_pow, map_pow]
  have H := ordinate_identity (c z) (t (K := K)) hz'
  simp only [hs] at H
  unfold r₁ w
  rw [tateB_def]
  exact curve_ratio_of_homogeneous D_ne (V_ne z) (wDen_ne z) H

private theorem point_equation (z : K) (hz : z^4+z^3+z^2+z+1=0) :
    ((equation (tateB z)).toAffine).Equation (x₁ z) (y₁ z) := by
  have H := normalized_equation z hz
  rw [Equation, evalEval_polynomial]
  change (y₁ z)^2 + (1+tateB z)*x₁ z*y₁ z + tateB z*y₁ z -
    ((x₁ z)^3+tateB z*(x₁ z)^2+0*x₁ z+0) = 0
  unfold y₁ x₁
  linear_combination (tateB z)^3*(r₁ z)^2 * H

private theorem double_ratio_of_homogeneous {F : Type*} [Field F] {B D U V U' : F}
    (hD : D ≠ 0) (hV : V ≠ 0)
    (H : doubleNumerator B D U V = U' * doubleDenominator B D U V) :
    let b := B/D
    let r := U/V
    (U'/V) * (4*b*r^3+(b^2+6*b+1)*r^2+2*(b+1)*r+1) = b*r^4-(b+1)*r^2-2*r-1 := by
  dsimp only [doubleNumerator, doubleDenominator] at H
  dsimp only
  field_simp [hD,hV]
  linear_combination -H

private theorem normalized_double (z : K) (h : s z ^ 2+s z-1=0) :
    let b := tateB z
    let N (r : RatFunc K) := b*r^4-(b+1)*r^2-2*r-1
    let D (r : RatFunc K) := 4*b*r^3+(b^2+6*b+1)*r^2+2*(b+1)*r+1
    r₂ z * D (r₁ z) = N (r₁ z) ∧ r₁ z * D (r₂ z) = N (r₂ z) := by
  have hs : (c (s z))^2+c (s z)-1=0 := by
    simpa only [map_pow, map_sub, map_add, map_one, map_zero] using congrArg (c (K := K)) h
  dsimp only
  rw [tateB_def]
  exact ⟨double_ratio_of_homogeneous D_ne (V_ne z) (first_double_identity (c (s z)) t hs),
    double_ratio_of_homogeneous D_ne (V_ne z) (second_double_identity (c (s z)) t hs)⟩

private theorem double_eq_cross {F : Type*} [Field F] (b r r' : F)
    (H : r' * (4*b*r^3+(b^2+6*b+1)*r^2+2*(b+1)*r+1) = b*r^4-(b+1)*r^2-2*r-1) :
    (b*r') * ((equation b).ΨSq 2).eval (b*r) = ((equation b).Φ 2).eval (b*r) := by
  rw [Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃, ΨSq_two]
  simp only [Ψ₂Sq, Ψ₃, b₂, b₄, b₆, b₈, equation, tateNormalForm,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  linear_combination b^3 * H

private theorem double_with_abscissa {F : Type*} [Field F] (b : F) [(equation b).IsElliptic]
    {x y x' : F} (h : (equation b).toAffine.Nonsingular x y)
    (H : x' * ((equation b).ΨSq 2).eval x = ((equation b).Φ 2).eval x) :
    ∃ (y' : F) (h' : (equation b).toAffine.Nonsingular x' y'),
      (2 : ℕ) • Point.some x y h = Point.some x' y' h' := by
  have hn : ((equation b).ΨSq 2).eval x ≠ 0 := by
    intro hzero
    have H₃ : (equation b).Ψ₃.eval x = 0 := by
      rw [ΨSq_two] at hzero
      rw [Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃, ΨSq_two, eval_sub, eval_mul, eval_X, hzero, mul_zero, mul_zero, zero_sub] at H
      exact neg_eq_zero.mp H.symm
    rw [ΨSq_two] at hzero
    exact (equation b).eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero (equation b).isUnit_Δ.ne_zero H₃
      (by simpa only [ΨSq_two] using hzero)
  have hne : (2 : ℕ) • Point.some x y h ≠ 0 := by
    intro hz
    exact hn (((equation b).eval_ΨSq_eq_zero_iff_zsmul_eq_zero h 2).mpr
      (zsmul_fromAffine_eq_zero_iff.mpr hz))
  cases he : (2 : ℕ) • Point.some x y h with
  | zero => exact (hne he).elim
  | some a d hd =>
    have he' : (2 : ℤ) • Point.some x y h = Point.some a d hd := he
    have hf := (equation b).mul_eval_ΨSq_eq_eval_Φ_of_zsmul h hd he'
    have hx : a = x' := mul_right_cancel₀ hn (hf.trans H.symm)
    subst a
    exact ⟨d,hd,rfl⟩

private theorem x₁_ne_x₂ (z : K) (h : s z ^ 2+s z-1=0) (h5 : (5 : K) ≠ 0)
    (hb : tateB z ≠ 0) : x₁ z ≠ x₂ z := by
  intro he
  have H := mul_left_cancel₀ hb he
  unfold r₁ r₂ at H
  have HH := (div_left_inj₀ (V_ne z)).mp H
  unfold ratioNumerator doubleRatioNumerator at HH
  have H0 : c (s z)*c (1+2*s z)*t = 0 := by
    rw [map_add c 1 (2*s z), map_mul c (2 : K) (s z), map_one, map_ofNat]
    linear_combination -HH
  exact (mul_ne_zero (mul_ne_zero (((_root_.map_ne_zero (c (K := K))).mpr (period_ne_zero z h)))
    (((_root_.map_ne_zero (c (K := K))).mpr (period_separation z h h5)))) RatFunc.X_ne_zero) H0

private theorem x₁_ne_zero (z : K) (h : s z ^ 2+s z-1=0) (hb : tateB z ≠ 0) : x₁ z ≠ 0 := by
  have H := polynomial_eval_ne (q := X^2 - C (1+s z)*X + 1) (a := 0) (by simp)
  have H' : t^2 - (1+c (s z))*t+1 ≠ 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X,
      RatFunc.algebraMap_eq_C] using H
  exact mul_ne_zero hb (div_ne_zero (mul_ne_zero (((_root_.map_ne_zero (c (K := K))).mpr (period_ne_zero z h))) H') (V_ne z))

private theorem x₁_ne_neg_b (z : K) (h : s z ^ 2+s z-1=0) (hb : tateB z ≠ 0) : x₁ z ≠ -tateB z := by
  intro H
  have H' : r₁ z = -1 := mul_left_cancel₀ hb (by simpa only [x₁, mul_neg, mul_one] using H)
  have hp : (2*s z-1)*(-3-2*s z) = -1 := by linear_combination -4*h
  have h0 : 2*s z - 1 ≠ 0 := fun hh ↦ by rw [hh, zero_mul] at hp; simp at hp
  have H₀ := polynomial_eval_ne (q := C (s z)*(X^2-C (1+s z)*X+1)+(X+1)*(X+C (s z)-1)) (a := 0) (by
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add, one_mul, mul_one]
    convert h0 using 1
    ring)
  have hh : ratioNumerator (c (s z)) t = -ratioDenominator (c (s z)) t :=
    ((div_eq_iff (V_ne z)).mp H').trans (neg_one_mul _)
  have he : ratioNumerator (c (s z)) t + ratioDenominator (c (s z)) t = 0 := by rw [hh, neg_add_cancel]
  apply H₀
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X, RatFunc.algebraMap_eq_C,
    ratioNumerator, ratioDenominator] using he

variable (z : K) (hz : z^4+z^3+z^2+z+1=0) (h5 : (5 : K) ≠ 0)

include hz h5 in
theorem secondElliptic : (equation (tateB z)).IsElliptic :=
  elliptic_of_transcendental (tateB_transcendental z hz h5)

/-- The second explicit point, with abscissa outside the first cyclic group. -/
def secondPoint : (equation (tateB z)).toAffine.Point :=
  (fun h5 : (5 : K) ≠ 0 ↦
    letI := secondElliptic z hz h5
    .some (x₁ z) (y₁ z) ((equation_iff_nonsingular (W := (equation (tateB z)).toAffine)).mp
      (point_equation z hz))) h5

theorem secondPoint_five_smul : 5 • secondPoint z hz h5 = 0 := by
  let := secondElliptic z hz h5
  let b := tateB z
  have hb : b ≠ 0 := by
    change tateB z ≠ 0
    exact fun H ↦ tateB_transcendental z hz h5 (H ▸ isAlgebraic_zero)
  have hs := period_quadratic z hz
  let h := (equation_iff_nonsingular (W := (equation b).toAffine)).mp (point_equation z hz)
  let Q : (equation b).toAffine.Point := Point.some (x₁ z) (y₁ z) h
  obtain ⟨v,hv,hd⟩ := double_with_abscissa b h (double_eq_cross b (r₁ z) (r₂ z) (normalized_double z hs).1)
  obtain ⟨w,hw,hh⟩ := double_with_abscissa b hv (double_eq_cross b (r₂ z) (r₁ z) (normalized_double z hs).2)
  have h4 : 4 • Q = Point.some (x₁ z) w hw := by
    change (2 * 2 : ℕ) • Q = _
    rw [mul_smul]
    change (2 : ℕ) • ((2 : ℕ) • Point.some (x₁ z) (y₁ z) h) = _
    rw [hd, hh]
  have hsign := Point.X_eq_iff (h₁ := hw) (h₂ := h).mp rfl
  rcases hsign with hp | hm
  · have h3 : 3 • Q = 0 := by
      have H : 3 • Q + Q = Q := by
        rw [← succ_nsmul Q 3, h4]
        exact hp
      exact add_right_cancel (H.trans (zero_add Q).symm)
    have he : (2 : ℕ) • Q = -Q := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [succ_nsmul] using h3
    have hx : Point.some (x₂ z) v hv = -Q := hd.symm.trans he
    exact (x₁_ne_x₂ z hs h5 hb) ((Point.X_eq_iff (h₁ := hv) (h₂ := h)).mpr (Or.inr hx)).symm |>.elim
  · change 5 • Q = 0
    rw [show (5 : ℕ) = 4+1 by decide, succ_nsmul, h4, hm]
    exact neg_add_cancel Q

private theorem tatePoint_double {F : Type*} [Field F] (b : F) [(equation b).IsElliptic] :
    ∃ (y : F) (h : (equation b).toAffine.Nonsingular (-b) y),
      (2 : ℕ) • tatePoint b = Point.some (-b) y h := by
  apply double_with_abscissa b (tatePoint_nonsingular b)
  rw [Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃, ΨSq_two]
  simp [Ψ₂Sq, Ψ₃, b₈, b₆, b₄, equation, tateNormalForm]

private theorem secondPoint_ne_small_multiple (n : ℕ) (hn : n < 5) :
    secondPoint z hz h5 ≠ n • (letI := secondElliptic z hz h5; tatePoint (tateB z)) := by
  let := secondElliptic z hz h5
  let b := tateB z
  have hb : tateB z ≠ 0 := fun H ↦ tateB_transcendental z hz h5 (H ▸ isAlgebraic_zero)
  have hs := period_quadratic z hz
  let P := tatePoint b
  let Q := secondPoint z hz h5
  let hQ := (equation_iff_nonsingular (W := (equation b).toAffine)).mp (point_equation z hz)
  have eQ : Q = Point.some (x₁ z) (y₁ z) hQ := rfl
  have hP : P = Point.some 0 0 (tatePoint_nonsingular b) := rfl
  obtain ⟨y,hy,h₂⟩ := tatePoint_double b
  have h₃ : (3 : ℕ) • P = -((2 : ℕ) • P) := eq_neg_of_add_eq_zero_left (by
    rw [←add_nsmul]
    exact tatePoint_five_smul b)
  have h₄ : (4 : ℕ) • P = -P := eq_neg_of_add_eq_zero_left (by
    rw [←succ_nsmul]
    exact tatePoint_five_smul b)
  change Q ≠ n • P
  intro H
  interval_cases n
  · rw [zero_nsmul, eQ] at H
    exact Point.some_ne_zero hQ H
  · rw [one_nsmul, eQ, hP] at H
    exact x₁_ne_zero z hs hb (Point.X_eq_iff.mpr (Or.inl H))
  · rw [show (2 : ℕ) • P = _ from h₂, eQ] at H
    exact x₁_ne_neg_b z hs hb (Point.X_eq_iff.mpr (Or.inl H))
  · rw [h₃, show (2 : ℕ) • P = _ from h₂, eQ] at H
    exact x₁_ne_neg_b z hs hb (Point.X_eq_iff.mpr (Or.inr H))
  · rw [h₄, eQ, hP] at H
    exact x₁_ne_zero z hs hb (Point.X_eq_iff.mpr (Or.inr H))

include hz h5 in
/-- The two explicit rational points give an injective marking of the full five-torsion. -/
theorem exists_injective_mark :
    ∃ φ : ZMod 5 × ZMod 5 →+ (equation (tateB z)).toAffine.Point, Function.Injective φ := by
  let := secondElliptic z hz h5
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := (equation (tateB z)).toAffine.Point
  let G := AddSubgroup.torsionBy A (5 : ℤ)
  let : Module (ZMod 5) G := AddSubgroup.torsionBy.zmodModule
  let P : G := ⟨tatePoint (tateB z), AddSubgroup.torsionBy.nsmul_iff.mpr (tatePoint_five_smul _)⟩
  let Q : G := ⟨secondPoint z hz h5, AddSubgroup.torsionBy.nsmul_iff.mpr (secondPoint_five_smul z hz h5)⟩
  let φ : ZMod 5 × ZMod 5 →+ G := {
    toFun v := v.1 • P + v.2 • Q
    map_zero' := by change (0 : ZMod 5) • P + (0 : ZMod 5) • Q = 0; simp
    map_add' := by
      intro a b
      change (a.1+b.1) • P + (a.2+b.2) • Q = (a.1 • P + a.2 • Q) + (b.1 • P + b.2 • Q)
      simp only [add_smul]
      abel }
  refine ⟨G.subtype.comp φ, ?_⟩
  change Function.Injective (Subtype.val ∘ φ)
  apply Function.Injective.comp Subtype.val_injective
  apply (injective_iff_map_eq_zero φ).mpr
  rintro ⟨a,c⟩ h
  change a • P + c • Q = 0 at h
  by_cases hc : c = 0
  · subst c
    have hp : (a • P : G) = 0 := by simpa only [zero_smul, add_zero] using h
    have ha := smul_eq_zero.mp hp
    refine Prod.ext (ha.resolve_right ?_) rfl
    intro H
    exact tatePoint_ne_zero _ (congrArg Subtype.val H)
  · have H : c • Q = -(a • P) := eq_neg_of_add_eq_zero_right h
    have HQ : Q = (-(c⁻¹*a)) • P := by
      have H' := congrArg (c⁻¹ • ·) H
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_neg, neg_smul] using H'
    have he := congrArg Subtype.val HQ
    change secondPoint z hz h5 = (-(c⁻¹*a) : ZMod 5).val • tatePoint (tateB z) at he
    exact (secondPoint_ne_small_multiple z hz h5 _ (ZMod.val_lt _) he).elim

#print axioms secondPoint_five_smul
#print axioms exists_injective_mark

end
end IgusaLevelFive
