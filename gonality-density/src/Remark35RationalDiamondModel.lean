import Remark35RationalDiamondArithmetic

/-! The explicit automorphism of the plane quintic above the degree-five pencil and its effect
on the marked elliptic curve. -/

open Polynomial WeierstrassCurve TauCeti
open scoped Polynomial IntermediateField Classical

namespace Remark35Rational.PlaneCoordinates
open Certificate

noncomputable section

local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance : Algebra ℚ PlaneField := AdjoinRoot.instAlgebra polynomial

private theorem hD : decode scaleDen ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem hW : decode wImageDen ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem hR : decode rden ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem hS : decode sden ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem hS₁ : decode snum - decode sden ≠ 0 := by
  have h := decode_ne_zero 1 (snum-sden) (by decide +kernel)
  simpa only [decode_sub] using h

private theorem r_ne : r ≠ 0 := div_ne_zero (decode_ne_zero 1 _ (by decide +kernel)) hR
private theorem s_ne : s ≠ 0 := div_ne_zero (decode_ne_zero 1 _ (by decide +kernel)) hS
private theorem r_ne_one' : r ≠ 1 := by
  have h := decode_ne_zero 1 (rnum-rden) (by decide +kernel)
  rw [decode_sub, sub_ne_zero] at h
  exact fun H ↦ h ((div_eq_one_iff_eq hR).mp H)
private theorem s_ne_one' : s ≠ 1 := fun H ↦ hS₁ (sub_eq_zero.mpr ((div_eq_one_iff_eq hS).mp H))

private theorem scaleA_eq : tateA r s = decode aScaled / decode scaleDen := by
  have h : tateA r s = (decode rden*decode sden-decode snum*(decode rnum-decode rden))/(decode rden*decode sden) := by
    simp only [tateA, r, s]
    field_simp [hR,hS]
  rw [h, div_eq_div_iff (mul_ne_zero hR hS) hD]
  linear_combination scaleACheck

private theorem scaleB_eq : tateB r s = decode bScaled / decode scaleDen := by
  have h : tateB r s = -(decode rnum*decode snum*(decode rnum-decode rden))/(decode rden^2*decode sden) := by
    simp only [tateB, r, s]
    field_simp [hR,hS]
  rw [h, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hR) hS) hD]
  linear_combination scaleBCheck

private theorem scaleX_eq : xSix r s = decode xScaled / decode scaleDen := by
  have h : xSix r s = decode snum*(decode rnum-decode rden)*(decode rnum*decode sden-decode snum*decode rden)/
      (decode rden^2*(decode snum-decode sden)^2) := by
    simp only [xSix, r, s]
    field_simp [hR,hS,hS₁,sub_ne_zero.mpr s_ne_one']
  rw [h, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hR) (pow_ne_zero _ hS₁)) hD]
  linear_combination scaleXCheck

private theorem scaleY_eq : ySix r s = decode snum^2*(decode rnum-decode rden)^2*
      (decode rnum*decode snum-2*decode rnum*decode sden+decode rden*decode sden)/
      (decode rden^3*(decode snum-decode sden)^3) := by
  simp only [ySix, r, s]
  field_simp [hR,hS,hS₁,sub_ne_zero.mpr s_ne_one']

private theorem scaleY_eq' : ySix r s = decode yScaled / decode scaleDen := by
  rw [scaleY_eq, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hR) (pow_ne_zero _ hS₁)) hD]
  linear_combination scaleYCheck

abbrev wSix : PlaneField := decode wImageNum / decode wImageDen
abbrev vSix : PlaneField := wSix / u

private theorem vSix_equation : (planePolynomial u).eval vSix = 0 := by
  have h : (u^4*decode wImageDen^5)*(planePolynomial u).eval vSix =
      wRelation u (decode wImageNum) (decode wImageDen) := by
    simp only [planePolynomial, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
      vSix, wSix, wRelation]
    field_simp [hW,u_transcendental.ne_zero]
  rw [wRootCheck] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (pow_ne_zero _ u_transcendental.ne_zero) (pow_ne_zero _ hW))

private def modelDiamondHom : PlaneField →ₐ[RatFunc ℚ] PlaneField := by
  refine AdjoinRoot.liftAlgHom polynomial (Algebra.ofId (RatFunc ℚ) PlaneField) vSix ?_
  change polynomial.eval₂ (algebraMap (RatFunc ℚ) PlaneField) vSix = 0
  rw [← eval_map, map_planePolynomial]
  exact vSix_equation

/-- The nontrivial automorphism fixing the rational pencil and rotating the marking. -/
def modelDiamond6 : PlaneField ≃ₐ[RatFunc ℚ] PlaneField := by
  let : FiniteDimensional (RatFunc ℚ) PlaneField := Module.finite_of_finrank_pos (by
    rw [planeField_degree]; decide)
  exact AlgEquiv.ofBijective modelDiamondHom ⟨modelDiamondHom.injective,
    (LinearMap.injective_iff_surjective (f := modelDiamondHom.toLinearMap)).mp modelDiamondHom.injective⟩

@[simp] theorem modelDiamond6_u : modelDiamond6 u = u := modelDiamond6.commutes _

@[simp] theorem modelDiamond6_v : modelDiamond6 v = vSix := by
  change modelDiamondHom (AdjoinRoot.root polynomial) = _
  simp [modelDiamondHom]

@[simp] theorem modelDiamond6_w : modelDiamond6 w = wSix := by
  simp only [w, map_mul, modelDiamond6_u, modelDiamond6_v, vSix]
  field_simp [u_transcendental.ne_zero]

theorem modelDiamond6_ne_one : modelDiamond6 ≠ 1 := by
  have H := decode_ne_zero 1 (wImageNum-paramW*wImageDen) (by decide +kernel)
  rw [decode_sub, decode_mul, decode_w, sub_ne_zero] at H
  intro h
  have he : modelDiamond6 w = w := by rw [h]; rfl
  rw [modelDiamond6_w, div_eq_iff hW] at he
  exact H he

private theorem decode_rotated (p : Reduced) :
    decode (rotated p) = decodeAt p wSix * decode wImageDen^4 := by
  rw [decodeAt_eq_ofCoefficient]
  simp only [rotated, replaceW, decode_mul, decode_add, decode_pow, wSix]
  field_simp [hW]

private theorem modelDiamond6_scaled (p : Reduced) :
    modelDiamond6 (decode p / decode scaleDen) =
      decode (rotated p)/(decode wImageDen^4*decode scaleDen) := by
  have he : scaleDen = ofCoefficient scaleDen.c0 := rfl
  have hσD : modelDiamond6 (decode scaleDen) = decode scaleDen := by
    rw [he]
    exact map_decode_ofCoefficient modelDiamond6.toRingHom modelDiamond6_u _
  rw [_root_.map_div₀, hσD, decode_rotated]
  have h := map_decode modelDiamond6.toRingHom modelDiamond6_u p
  change modelDiamond6 (decode p) = decodeAt p (modelDiamond6 w) at h
  rw [h, modelDiamond6_w]
  field_simp [hD,hW]

private theorem rise_psiTwo : W.ψ₂.evalEval (xSix r s) (ySix r s) =
    psiTwoValue / decode scaleDen^2 := by
  change W.toAffine.polynomialY.evalEval _ _ = _
  rw [Affine.evalEval_polynomialY]
  change 2*ySix r s + tateA r s*xSix r s + tateB r s = _
  rw [scaleA_eq,scaleB_eq,scaleX_eq,scaleY_eq']
  dsimp [psiTwoValue,psiTwoScaled]
  field_simp [hD]

private theorem rise_psiThree : W.Ψ₃.eval (xSix r s) =
    psiThreeValue / decode scaleDen^5 := by
  simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  rw [tateNormalForm_b₂, tateNormalForm_b₄, tateNormalForm_b₆, tateNormalForm_b₈]
  change 3*xSix r s^4 + (tateA r s^2+4*tateB r s)*xSix r s^3 +
    3*(tateA r s*tateB r s)*xSix r s^2 + 3*tateB r s^2*xSix r s + tateB r s^3 = _
  rw [scaleA_eq,scaleB_eq,scaleX_eq]
  dsimp [psiThreeValue,psiThreeScaled]
  field_simp [hD]

private theorem rise_slopeNumerator : W.a₄ + 2*xSix r s*W.a₂-ySix r s*W.a₁+3*xSix r s^2 =
    slopeValue / decode scaleDen^2 := by
  change 0+2*xSix r s*tateB r s-ySix r s*tateA r s+3*xSix r s^2 = _
  rw [scaleA_eq,scaleB_eq,scaleX_eq,scaleY_eq']
  dsimp [slopeValue,slopeScaled]
  field_simp [hD]
  ring

/-- The distinguished rational point on the generic marked model. -/
def modelP : W.toAffine.Point :=
  .some 0 0 (nonsingular_tateNormalForm_zero (tateA r s) (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero r_ne s_ne) (sub_ne_zero.mpr r_ne_one'))))

theorem modelP_order : addOrderOf modelP = 25 := by
  classical
  obtain ⟨_,h⟩ := model_marking_exactOrder
  exact ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp h).2

theorem modelP_coefficients : PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, modelP⟩ =
    (tateA r s,tateB r s) := by
  exact PointedWeierstrassCurve.tateNormalFormCoeffs_tateNormalForm (tateA r s)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero r_ne s_ne) (sub_ne_zero.mpr r_ne_one')))

/-- Substitution by the explicit automorphism has the same effect on the pair of Tate
coefficients as moving the marking from `P` to `6P`. -/
theorem modelDiamond6_coefficients : PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, (6 : ℕ) • modelP⟩ =
    (modelDiamond6 (tateA r s), modelDiamond6 (tateB r s)) := by
  classical
  obtain ⟨h₆,h6⟩ := sixth_multiple r s r_ne s_ne r_ne_one' s_ne_one'
  change (6 : ℕ) • modelP = .some _ _ h₆ at h6
  rw [h6, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
    rise_psiTwo, rise_psiThree, rise_slopeNumerator]
  apply Prod.ext
  · change (psiThreeValue / decode scaleDen^5)*(psiTwoValue / decode scaleDen^2)⁻¹^3*
      (W.a₁+2*((slopeValue / decode scaleDen^2)*(psiTwoValue / decode scaleDen^2)⁻¹)) =
        modelDiamond6 (tateA r s)
    change (psiThreeValue / decode scaleDen^5)*(psiTwoValue / decode scaleDen^2)⁻¹^3*
      (tateA r s+2*((slopeValue / decode scaleDen^2)*(psiTwoValue / decode scaleDen^2)⁻¹)) = _
    rw [scaleA_eq, modelDiamond6_scaled]
    have he : (psiThreeValue / decode scaleDen^5)*(psiTwoValue / decode scaleDen^2)⁻¹^3*
        (decode aScaled / decode scaleDen+2*((slopeValue / decode scaleDen^2)*(psiTwoValue / decode scaleDen^2)⁻¹)) =
        psiThreeValue*(decode aScaled*psiTwoValue+2*slopeValue*decode scaleDen)/psiTwoValue^4 := by
      field_simp [hD,psiTwoValue_ne_zero]
    rw [he, div_eq_div_iff (pow_ne_zero _ psiTwoValue_ne_zero) (mul_ne_zero (pow_ne_zero _ hW) hD)]
    linear_combination -rotateACheck
  · change (psiThreeValue / decode scaleDen^5)^3*(psiTwoValue / decode scaleDen^2)⁻¹^8 =
      modelDiamond6 (tateB r s)
    rw [scaleB_eq, modelDiamond6_scaled]
    have he : (psiThreeValue / decode scaleDen^5)^3*(psiTwoValue / decode scaleDen^2)⁻¹^8 =
        psiThreeValue^3*decode scaleDen/psiTwoValue^8 := by
      field_simp [hD,psiTwoValue_ne_zero]
    rw [he, div_eq_div_iff (pow_ne_zero _ psiTwoValue_ne_zero) (mul_ne_zero (pow_ne_zero _ hW) hD)]
    linear_combination -rotateBCheck

#print axioms modelDiamond6_ne_one
#print axioms modelDiamond6_coefficients

end
end Remark35Rational.PlaneCoordinates
