import Remark35RationalTorsionCertificate
import Remark35RationalTate

/-! The exact-order-25 Tate marking on the degree-five plane model. -/

open Polynomial WeierstrassCurve TauCeti

namespace Remark35Rational.PlaneCoordinates
open Certificate

noncomputable section

abbrev r : PlaneField := decode rnum / decode rden
abbrev s : PlaneField := decode snum / decode sden

private theorem rd_ne_zero : decode rden ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem sd_ne_zero : decode sden ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem rn_ne_zero : decode rnum ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem sn_ne_zero : decode snum ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem rn_ne_rd : decode rnum ≠ decode rden := by
  have h := decode_ne_zero 1 (rnum-rden) (by decide +kernel)
  rwa [decode_sub, sub_ne_zero] at h

private theorem r_ne_zero : r ≠ 0 := div_ne_zero rn_ne_zero rd_ne_zero
private theorem s_ne_zero : s ≠ 0 := div_ne_zero sn_ne_zero sd_ne_zero
private theorem r_ne_one : r ≠ 1 := fun h ↦ rn_ne_rd ((div_eq_one_iff_eq rd_ne_zero).mp h)

abbrev W := tateCurve r s

def coeffDen : Reduced := rden^2*sden

def coeffA : Reduced := rden*(rden*sden-snum*(rnum-rden))
def coeffB : Reduced := -(rnum*snum*(rnum-rden))

def B₂ : Reduced := coeffA^2 + 4*coeffB*coeffDen

def B₄ : Reduced := coeffA * coeffB

def B₆ : Reduced := coeffB^2

def B₈ : Reduced := coeffB^3

def discr : Reduced := -(B₂^2*B₈) - 8*B₄^3*coeffDen - 27*B₆^2*coeffDen^3 +
  9*B₂*B₄*B₆*coeffDen

private theorem coeffDen_ne_zero : decode coeffDen ≠ 0 := by
  rw [coeffDen, decode_mul, decode_pow]
  exact mul_ne_zero (pow_ne_zero _ rd_ne_zero) sd_ne_zero

private theorem tateA_eq : tateA r s = decode coeffA / decode coeffDen := by
  simp only [coeffA, coeffDen, decode_mul, decode_sub, decode_pow, tateA, r, s]
  field_simp [rd_ne_zero, sd_ne_zero]

private theorem tateB_eq : tateB r s = decode coeffB / decode coeffDen := by
  simp only [coeffB, coeffDen, decode_mul, decode_sub, decode_pow, decode_neg, tateB, r, s]
  field_simp [rd_ne_zero, sd_ne_zero]

private theorem b₂_eq : W.b₂ = decode B₂ / decode coeffDen^2 := by
  rw [tateNormalForm_b₂, tateA_eq, tateB_eq]
  simp only [B₂, decode_add, decode_mul, decode_pow, decode_nat 4, Nat.cast_ofNat]
  field_simp [coeffDen_ne_zero]

private theorem b₄_eq : W.b₄ = decode B₄ / decode coeffDen^2 := by
  rw [tateNormalForm_b₄, tateA_eq, tateB_eq]
  simp only [B₄, decode_mul]
  field_simp [coeffDen_ne_zero]

private theorem b₆_eq : W.b₆ = decode B₆ / decode coeffDen^2 := by
  rw [tateNormalForm_b₆, tateB_eq, B₆, decode_pow, div_pow]

private theorem b₈_eq : W.b₈ = decode B₈ / decode coeffDen^3 := by
  rw [tateNormalForm_b₈, tateB_eq, B₈, decode_pow, div_pow]

private theorem delta_eq : W.Δ = decode discr / decode coeffDen^7 := by
  rw [WeierstrassCurve.Δ, b₂_eq, b₄_eq, b₆_eq, b₈_eq]
  simp only [discr, decode_add, decode_sub, decode_mul, decode_pow, decode_neg,
    decode_nat 8, decode_nat 9, decode_nat 27, Nat.cast_ofNat]
  field_simp [coeffDen_ne_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem discr_ne_zero : decode discr ≠ 0 := by
  apply decode_ne_zero_of_specializeOne
  simp only [discr, B₂, B₄, B₆, B₈, coeffA, coeffB, coeffDen, rnum, rden, snum, sden,
    xnum, xden, ynum, yden, specializeOne_add, specializeOne_sub, specializeOne_mul,
    specializeOne_neg, specializeOne_pow, specializeOne_u, specializeOne_w,
    specializeOne_ofNat 4, specializeOne_ofNat 8, specializeOne_ofNat 9,
    specializeOne_ofNat 27]
  decide +kernel

instance W_elliptic : W.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (delta_eq ▸ div_ne_zero discr_ne_zero (pow_ne_zero _ coeffDen_ne_zero))⟩

private theorem hom₂_decode : decode h₂ = hom₂ r 1 s 1 * decode rden * decode sden^2 := by
  simp only [h₂, hom₂, r, s, decode_add, decode_sub, decode_mul, decode_pow,
    decode_nat 3, Nat.cast_ofNat, one_pow, mul_one, one_mul]
  field_simp [rd_ne_zero, sd_ne_zero]

private theorem hom₃_decode : decode h₃ = hom3 r 1 s 1 * decode rden^3 * decode sden^5 := by
  simp only [h₃, hom3, r, s, decode_add, decode_sub, decode_mul, decode_pow, decode_neg,
    decode_nat 4, decode_nat 5, decode_nat 7, decode_nat 10, decode_nat 18,
    decode_nat 19, Nat.cast_ofNat, one_pow, mul_one, one_mul]
  field_simp [rd_ne_zero, sd_ne_zero]

private theorem hom₄_decode : decode h₄ = hom4 r 1 s 1 * decode rden^5 * decode sden^7 := by
  simp only [h₄, hom4, r, s, decode_add, decode_sub, decode_mul, decode_pow, decode_neg,
    decode_nat 3, decode_nat 5, decode_nat 6, decode_nat 9, decode_nat 10,
    decode_nat 15, decode_nat 16, decode_nat 35, decode_nat 50, decode_nat 51,
    decode_nat 60, decode_nat 70, decode_nat 85, Nat.cast_ofNat, one_pow, mul_one, one_mul]
  field_simp [rd_ne_zero, sd_ne_zero]

private theorem normalized_torsion : r*(hom3 r 1 s 1)^3 - (hom4 r 1 s 1)*(hom₂ r 1 s 1)^4 = 0 := by
  have h := torsionNumerator_zero
  rw [torsionNumerator, decode_sub, decode_mul, decode_mul, decode_mul,
    decode_pow, decode_pow, hom₂_decode, hom₃_decode, hom₄_decode] at h
  have hR : decode rnum = r * decode rden := (div_mul_cancel₀ _ rd_ne_zero).symm
  rw [hR] at h
  have hMul : r * decode rden * (hom3 r 1 s 1 * decode rden ^ 3 * decode sden ^ 5) ^ 3 -
      decode rden * (hom4 r 1 s 1 * decode rden ^ 5 * decode sden ^ 7) *
        (hom₂ r 1 s 1 * decode rden * decode sden ^ 2) ^ 4 =
      (decode rden ^ 10 * decode sden ^ 15) *
        (r * (hom3 r 1 s 1)^3 - (hom4 r 1 s 1)*(hom₂ r 1 s 1)^4) := by ring
  rw [hMul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ rd_ne_zero) (pow_ne_zero _ sd_ne_zero))

private theorem eval_prePsi₅_formula {F : Type*} [Field F] (r s : F) :
    ((tateCurve r s).preΨ 5).eval (xFive r s) =
      r^8*s^9*(r*(hom3 r 1 s 1)^3 - (hom4 r 1 s 1)*(hom₂ r 1 s 1)^4) := by
  let E := tateCurve r s
  let x := xFive r s
  have h2 : E.Ψ₂Sq.eval x = r^2*s^2*(hom₂ r 1 s 1)^2 := by
    simp [E, x, WeierstrassCurve.Ψ₂Sq, hom₂, tateNormalForm_b₂,
      tateNormalForm_b₄, tateNormalForm_b₆]
    ring
  have h3 : E.Ψ₃.eval x = -(r^3*s^3*hom3 r 1 s 1) := by
    simp [E, x, WeierstrassCurve.Ψ₃, hom3, tateNormalForm_b₂,
      tateNormalForm_b₄, tateNormalForm_b₆, tateNormalForm_b₈]
    ring
  have h4 : E.preΨ₄.eval x = -(r^4*s^5*hom4 r 1 s 1) := by
    simp [E, x, WeierstrassCurve.preΨ₄, hom4, tateNormalForm_b₂,
      tateNormalForm_b₄, tateNormalForm_b₆, tateNormalForm_b₈]
    ring
  change (E.preΨ 5).eval x = _
  rw [show (5 : ℤ) = ↑(5 : ℕ) from rfl, preΨ_ofNat, E.preΨ'_odd 0]
  norm_num [h2, h3, h4]
  ring

/-- The generic marked curve on the optimized plane model has exact order 25. -/
theorem model_marking_exactOrder :
    (tateA r s, tateB r s) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder PlaneField 25 := by
  classical
  apply tate_exact_order_25 r s r_ne_zero s_ne_zero r_ne_one W_elliptic
  rw [eval_prePsi₅_formula, normalized_torsion, mul_zero]

#print axioms model_marking_exactOrder

end
end Remark35Rational.PlaneCoordinates
