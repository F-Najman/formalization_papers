import Remark35RationalEquation
import Remark35RationalTate
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! The two Tate coefficients of the plane family cannot both be algebraic over the base field. -/

open Polynomial TauCeti
open scoped Polynomial IntermediateField

namespace Remark35Rational.PlaneCoordinates
open Certificate

noncomputable section

local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance : Algebra ℚ PlaneField := AdjoinRoot.instAlgebra polynomial

abbrev y : PlaneField := decode ynum / decode yden

private theorem hd_r : decode rden ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem hd_s : decode sden ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem hd_y : decode yden ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)
private theorem hn_s : decode snum ≠ 0 := decode_ne_zero 1 _ (by decide +kernel)

private theorem s_ne_zero : decode snum / decode sden ≠ 0 := div_ne_zero hn_s hd_s
private theorem r_ne_one : decode rnum / decode rden ≠ 1 := by
  intro h
  have hne := decode_ne_zero 1 (rnum-rden) (by decide +kernel)
  rw [decode_sub, sub_ne_zero] at hne
  exact hne ((div_eq_one_iff_eq hd_r).mp h)

private theorem y_ne_one : y ≠ 1 := by
  intro h
  have hne := decode_ne_zero 1 (ynum-yden) (by decide +kernel)
  rw [decode_sub, sub_ne_zero] at hne
  exact hne ((div_eq_one_iff_eq hd_y).mp h)

private theorem y_formula : y = (u-v-1)/u := by
  simp only [y, ynum, yden, decode_pow, decode_sub, decode_u, decode_w, w]
  field_simp [u_transcendental.ne_zero]

private theorem y_transcendental : Transcendental ℚ y := by
  intro hy
  let K := ℚ⟮y⟯
  let : Algebra ℚ K := K.algebra'
  let : Algebra.IsAlgebraic ℚ K := IntermediateField.isAlgebraic_adjoin_simple
    (isAlgebraic_iff_isIntegral.mp hy)
  have ht : Transcendental K u := u_transcendental.extendScalars K
  let yy : K := IntermediateField.AdjoinSimple.gen ℚ y
  have hyy : (yy : PlaneField) = y := rfl
  have hne : 1 - yy ≠ 0 := by
    intro h
    apply y_ne_one
    exact congrArg (fun z : K ↦ (z : PlaneField)) (sub_eq_zero.mp h).symm
  let V : K[X] := C (1 - yy) * X - 1
  let p : (K[X])[X] := planePolynomial (X : K[X])
  let g : K[X] := p.eval V
  have hg : g.natDegree = 10 := by
    simp only [g, p, planePolynomial, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    dsimp only [V]
    compute_degree!
  have hv : (1-y)*u-1 = v := by
    rw [y_formula]
    field_simp [u_transcendental.ne_zero]
    ring
  have he : aeval u V = v := by
    simpa [V, hyy] using hv
  have hmap : p.map (aeval (R := K) u).toRingHom = planePolynomial u := by
    simp [p, planePolynomial, map_ofNat]
  have heq : aeval u g = 0 := by
    calc (aeval (R := K) u) g = eval ((aeval (R := K) u) V) (p.map (aeval (R := K) u).toRingHom) :=
          (eval_map_apply (p := p) (aeval (R := K) u).toRingHom V).symm
      _ = 0 := by rw [he, hmap, plane_equation]
  exact ht ⟨g, by intro e; rw [e, natDegree_zero] at hg; omega, heq⟩

private theorem inverse_relation (r s : PlaneField)
    (hr : r = decode rnum / decode rden) (hs : s = decode snum / decode sden) :
    (r-s^2+s-1)*y = -r*s+2*r-1 := by
  have hRN : decode rnum = decode xnum ^ 2 * decode ynum -
      decode xnum * decode xden * decode ynum + decode xden^2*(decode ynum-decode yden) := by
    simp only [rnum, decode_mul, decode_sub, decode_add, decode_pow]
  have hRD : decode rden = decode xnum ^ 2 * decode ynum - decode xnum * decode xden * decode yden := by
    simp only [rden, decode_mul, decode_sub, decode_pow]
  have hSN : decode snum = decode xnum * decode ynum + decode xden * (decode yden - decode ynum) := by
    simp only [snum, decode_add, decode_mul, decode_sub]
  have hSD : decode sden = decode xnum * decode ynum := by simp only [sden, decode_mul]
  have hdR := hRD ▸ hd_r
  have hdS := hSD ▸ hd_s
  rw [hr, hs]
  simp only [y, hRN, hRD, hSN, hSD]
  have hd : decode xnum * decode ynum - decode xden * decode yden ≠ 0 := by
    intro hn
    apply hdR
    linear_combination decode xnum * hn
  field_simp [hdR, hd, left_ne_zero_of_mul hdS, right_ne_zero_of_mul hdS, hd_y]
  ring

/-- The generic marked curve cannot be defined over an algebraic extension of the constants. -/
theorem not_both_algebraic {r s : PlaneField}
    (hr : r = decode rnum / decode rden) (hs : s = decode snum / decode sden) :
    ¬ (IsAlgebraic ℚ (tateA r s) ∧ IsAlgebraic ℚ (tateB r s)) := by
  rintro ⟨ha,hb⟩
  have hS0 : s ≠ 0 := hs.symm ▸ s_ne_zero
  have hR1 : r ≠ 1 := hr.symm ▸ r_ne_one
  have ha := isAlgebraic_iff_isIntegral.mp ha
  have hb := isAlgebraic_iff_isIntegral.mp hb
  have hr' : IsIntegral ℚ r := by
    have H := hb.div (ha.sub isIntegral_one)
    convert H using 1
    field_simp [tateA, tateB, hS0, sub_ne_zero.mpr hR1]
    ring
  have hs' : IsIntegral ℚ s := by
    have H := (isIntegral_one.sub ha).div (hr'.sub isIntegral_one)
    convert H using 1
    field_simp [tateA, sub_ne_zero.mpr hR1]
    ring
  have hcoeff : r-s^2+s-1 ≠ 0 := by
    intro h
    have hr_eq : r = s^2-s+1 := by linear_combination h
    have he := inverse_relation r s hr hs
    rw [h, zero_mul] at he
    have hpow : (s-1)^3 = 0 := by rw [hr_eq] at he; linear_combination he
    have heq : s = 1 := sub_eq_zero.mp (by
      by_contra hn
      exact pow_ne_zero 3 hn hpow)
    exact hR1 (by simp [hr_eq, heq])
  have he := inverse_relation r s hr hs
  have hy : y = (-r*s+2*r-1)/(r-s^2+s-1) :=
    (eq_div_iff hcoeff).2 ((mul_comm y _).trans he)
  apply y_transcendental
  apply IsIntegral.isAlgebraic
  rw [hy]
  apply IsIntegral.div
  · have hnum := (hr'.neg.mul hs').add (hr'.add hr') |>.sub isIntegral_one
    convert hnum using 1
    ring
  · exact ((hr'.sub (hs'.pow 2)).add hs').sub isIntegral_one

#print axioms not_both_algebraic

end
end Remark35Rational.PlaneCoordinates
