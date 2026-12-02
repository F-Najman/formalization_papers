import IgusaGammaOneTate
import IgusaSchweizerOddSeeds
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
import Mathlib.Tactic.ComputeDegree

/-! # Raw Tate equations for the Igusa recurrence
The evaluations at the marked origin are proved from the division-polynomial
recurrences over a commutative ring. The monic degrees in the first
parameter are 5, 6 and 9 at levels 17, 19 and 23.
See A. V. Sutherland, Constructing elliptic curves with prescribed torsion
over finite fields, Math. Comp. 81 (2012), 1131–1147. -/
open WeierstrassCurve Polynomial
namespace IgusaSchweizer
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type*} [CommRing R] (r s : R)

private abbrev rawCurve := WeierstrassCurve.tateNormalForm (1-(r-1)*s) (-(r*(r-1)*s))
private abbrev psi (n : ℕ) := ((rawCurve r s).preΨ' n).eval 0

private theorem factorTwoSq : (Polynomial.eval 0 (rawCurve r s).Ψ₂Sq)^2 = (r*(r-1)*s)^4 := by
  simp [rawCurve,WeierstrassCurve.Ψ₂Sq,WeierstrassCurve.b₆,WeierstrassCurve.tateNormalForm]
  ring

private theorem factor1 : psi r s 1 = 1 := by simp [psi]
private theorem factor2 : psi r s 2 = 1 := by simp [psi]
private theorem factor3 : psi r s 3 = r^3*(r-1)^3*s^3*(-1) := by
  simp [psi,rawCurve,WeierstrassCurve.Ψ₃,WeierstrassCurve.b₈,WeierstrassCurve.tateNormalForm]
  ring
private theorem factor4 : psi r s 4 = r^4*(r-1)^5*s^5*(-1) := by
  simp [psi,rawCurve,WeierstrassCurve.preΨ₄,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈,WeierstrassCurve.tateNormalForm]
  ring

private def raw5 (_r _s : R) : R :=
  (1)

private theorem factor5 : psi r s 5 = r^8 * (r - 1)^10 * s^9 * (raw5 r s) := by
  have residual : 1 * (-1) * 1^3 - r * 1 * (-1)^3 = (r - 1) * (raw5 r s) := by
    unfold raw5
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 0)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 0 ↔ True by decide, ite_true, ite_false] at h
  change psi r s 5 = _ at h
  rw [h]
  simp only [factor1 r s, factor2 r s, factor3 r s, factor4 r s, factorTwoSq r s]
  calc
    _ = r^8 * (r - 1)^9 * s^9 * (1 * (-1) * 1^3 - r * 1 * (-1)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw6 (_r s : R) : R :=
  (s - 1)

private theorem factor6 : psi r s 6 = r^11 * (r - 1)^13 * s^12 * (raw6 r s) := by
  have residual : 1 * 1^2 * (-1) * (raw5 r s) - s * 1 * (-1) * (-1)^2 = 1 * (raw6 r s) := by
    unfold raw5 raw6
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_even 0)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one] at h
  change psi r s 6 = _ at h
  rw [h]
  simp only [factor1 r s, factor2 r s, factor3 r s, factor4 r s, factor5 r s]
  calc
    _ = r^11 * (r - 1)^13 * s^12 * (1 * 1^2 * (-1) * (raw5 r s) - s * 1 * (-1) * (-1)^2) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw7 (r s : R) : R :=
  (-1) * r +
    (s)

private theorem factor7 : psi r s 7 = r^16 * (r - 1)^19 * s^18 * (raw7 r s) := by
  have residual : r * (raw5 r s) * (-1)^3 - s * 1 * (-1)^3 = 1 * (raw7 r s) := by
    unfold raw5 raw7
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 1)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 1 ↔ False by decide, ite_true, ite_false] at h
  change psi r s 7 = _ at h
  rw [h]
  simp only [factor2 r s, factor3 r s, factor4 r s, factor5 r s, factorTwoSq r s]
  calc
    _ = r^16 * (r - 1)^19 * s^18 * (r * (raw5 r s) * (-1)^3 - s * 1 * (-1)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw8 (r s : R) : R :=
  (2 - s) * r +
    (-1)

private theorem factor8 : psi r s 8 = r^20 * (r - 1)^24 * s^23 * (raw8 r s) := by
  have residual : r * (-1)^2 * (-1) * (raw6 r s) - (r - 1) * 1 * (-1) * (raw5 r s)^2 = 1 * (raw8 r s) := by
    unfold raw5 raw6 raw8
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_even 1)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one] at h
  change psi r s 8 = _ at h
  rw [h]
  simp only [factor2 r s, factor3 r s, factor4 r s, factor5 r s, factor6 r s]
  calc
    _ = r^20 * (r - 1)^24 * s^23 * (r * (-1)^2 * (-1) * (raw6 r s) - (r - 1) * 1 * (-1) * (raw5 r s)^2) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw9 (r s : R) : R :=
  r +
    (-s^2 + s - 1)

private theorem factor9 : psi r s 9 = r^27 * (r - 1)^32 * s^30 * (raw9 r s) := by
  have residual : s * (raw6 r s) * (-1)^3 - (r - 1) * (-1) * (raw5 r s)^3 = 1 * (raw9 r s) := by
    unfold raw5 raw6 raw9
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 2)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 2 ↔ True by decide, ite_true, ite_false] at h
  change psi r s 9 = _ at h
  rw [h]
  simp only [factor3 r s, factor4 r s, factor5 r s, factor6 r s, factorTwoSq r s]
  calc
    _ = r^27 * (r - 1)^32 * s^30 * (s * (raw6 r s) * (-1)^3 - (r - 1) * (-1) * (raw5 r s)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw10 (r s : R) : R :=
  (s^2 - 3*s + 1) * r +
    (s^2)

private theorem factor10 : psi r s 10 = r^32 * (r - 1)^39 * s^36 * (raw10 r s) := by
  have residual : s * (-1)^2 * (raw5 r s) * (raw7 r s) - r * (-1) * (raw5 r s) * (raw6 r s)^2 = 1 * (raw10 r s) := by
    unfold raw5 raw6 raw7 raw10
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_even 2)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one] at h
  change psi r s 10 = _ at h
  rw [h]
  simp only [factor3 r s, factor4 r s, factor5 r s, factor6 r s, factor7 r s]
  calc
    _ = r^32 * (r - 1)^39 * s^36 * (s * (-1)^2 * (raw5 r s) * (raw7 r s) - r * (-1) * (raw5 r s) * (raw6 r s)^2) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw11 (r s : R) : R :=
  (-1) * r^2 +
    (s^3 - 3*s^2 + 4*s) * r +
    (-s)

private theorem factor11 : psi r s 11 = r^40 * (r - 1)^48 * s^45 * (raw11 r s) := by
  have residual : (r - 1) * (raw7 r s) * (raw5 r s)^3 - r * (-1) * (raw6 r s)^3 = 1 * (raw11 r s) := by
    unfold raw5 raw6 raw7 raw11
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 3)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 3 ↔ False by decide, ite_true, ite_false] at h
  change psi r s 11 = _ at h
  rw [h]
  simp only [factor4 r s, factor5 r s, factor6 r s, factor7 r s, factorTwoSq r s]
  calc
    _ = r^40 * (r - 1)^48 * s^45 * ((r - 1) * (raw7 r s) * (raw5 r s)^3 - r * (-1) * (raw6 r s)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw12 (r s : R) : R :=
  (-s^2 + 4*s - 3) * r^2 +
    (-s^2 - 2*s + 3) * r +
    (s^3 - s^2 + s - 1)

private theorem factor12 : psi r s 12 = r^47 * (r - 1)^56 * s^53 * (raw12 r s) := by
  have residual : (r - 1) * (raw5 r s)^2 * (raw6 r s) * (raw8 r s) - 1 * (-1) * (raw6 r s) * (raw7 r s)^2 = 1 * (raw12 r s) := by
    unfold raw5 raw6 raw7 raw8 raw12
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_even 3)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one] at h
  change psi r s 12 = _ at h
  rw [h]
  simp only [factor4 r s, factor5 r s, factor6 r s, factor7 r s, factor8 r s]
  calc
    _ = r^47 * (r - 1)^56 * s^53 * ((r - 1) * (raw5 r s)^2 * (raw6 r s) * (raw8 r s) - 1 * (-1) * (raw6 r s) * (raw7 r s)^2) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw13 (r s : R) : R :=
  r^3 +
    (-s^4 + 5*s^3 - 9*s^2 + 4*s - 2) * r^2 +
    (-s^3 + 6*s^2 - 3*s + 1) * r +
    (-s^3)

private theorem factor13 : psi r s 13 = r^56 * (r - 1)^67 * s^63 * (raw13 r s) := by
  have residual : r * (raw8 r s) * (raw6 r s)^3 - 1 * (raw5 r s) * (raw7 r s)^3 = 1 * (raw13 r s) := by
    unfold raw5 raw6 raw7 raw8 raw13
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 4)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 4 ↔ True by decide, ite_true, ite_false] at h
  change psi r s 13 = _ at h
  rw [h]
  simp only [factor5 r s, factor6 r s, factor7 r s, factor8 r s, factorTwoSq r s]
  calc
    _ = r^56 * (r - 1)^67 * s^63 * (r * (raw8 r s) * (raw6 r s)^3 - 1 * (raw5 r s) * (raw7 r s)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw17 (r s : R) : R :=
  r^5 +
    (-s^6 + 9*s^5 - 31*s^4 + 50*s^3 - 39*s^2 + 10*s - 3) * r^4 +
    (-s^6 + 3*s^5 + 12*s^4 - 46*s^3 + 54*s^2 - 15*s + 3) * r^3 +
    (-s^6 - 3*s^5 + 9*s^4 + s^3 - 21*s^2 + 6*s - 1) * r^2 +
    (s^7 - 3*s^6 + 6*s^5 - 10*s^4 + 11*s^3) * r +
    (-s^3)

private theorem factor17 : psi r s 17 = r^96 * (r - 1)^115 * s^108 * (raw17 r s) := by
  have residual : s * (raw10 r s) * (raw8 r s)^3 - r * (raw7 r s) * (raw9 r s)^3 = 1 * (raw17 r s) := by
    unfold raw7 raw8 raw9 raw10 raw17
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 6)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 6 ↔ True by decide, ite_true, ite_false] at h
  change psi r s 17 = _ at h
  rw [h]
  simp only [factor7 r s, factor8 r s, factor9 r s, factor10 r s, factorTwoSq r s]
  calc
    _ = r^96 * (r - 1)^115 * s^108 * (s * (raw10 r s) * (raw8 r s)^3 - r * (raw7 r s) * (raw9 r s)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw19 (r s : R) : R :=
  (-1) * r^6 +
    (s^7 - 11*s^6 + 48*s^5 - 105*s^4 + 121*s^3 - 69*s^2 + 20*s + 1) * r^5 +
    (2*s^7 - 12*s^6 + 9*s^5 + 60*s^4 - 144*s^3 + 105*s^2 - 35*s) * r^4 +
    (3*s^7 - 3*s^6 - 21*s^5 + 30*s^4 + 41*s^3 - 51*s^2 + 21*s) * r^3 +
    (-s^9 + 6*s^8 - 21*s^7 + 50*s^6 - 66*s^5 + 31*s^4 - 25*s^3 + 18*s^2 - 7*s) * r^2 +
    (-3*s^6 + 15*s^5 - 10*s^4 + 6*s^3 - 3*s^2 + s) * r +
    (-s^6)

private theorem factor19 : psi r s 19 = r^120 * (r - 1)^144 * s^135 * (raw19 r s) := by
  have residual : r * (raw11 r s) * (raw9 r s)^3 - (r - 1) * (raw8 r s) * (raw10 r s)^3 = 1 * (raw19 r s) := by
    unfold raw8 raw9 raw10 raw11 raw19
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 7)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 7 ↔ False by decide, ite_true, ite_false] at h
  change psi r s 19 = _ at h
  rw [h]
  simp only [factor8 r s, factor9 r s, factor10 r s, factor11 r s, factorTwoSq r s]
  calc
    _ = r^120 * (r - 1)^144 * s^135 * (r * (raw11 r s) * (raw9 r s)^3 - (r - 1) * (raw8 r s) * (raw10 r s)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

private def raw23 (r s : R) : R :=
  (-1) * r^9 +
    (s^9 - 15*s^8 + 94*s^7 - 319*s^6 + 636*s^5 - 756*s^4 + 520*s^3 - 189*s^2 + 35*s + 2) * r^8 +
    (4*s^9 - 39*s^8 + 120*s^7 - 28*s^6 - 597*s^5 + 1341*s^4 - 1256*s^3 + 525*s^2 - 105*s - 1) * r^7 +
    (10*s^9 - 45*s^8 - 24*s^7 + 357*s^6 - 324*s^5 - 570*s^4 + 1130*s^3 - 576*s^2 + 126*s) * r^6 +
    (-s^13 + 14*s^12 - 93*s^11 + 370*s^10 - 970*s^9 + 1827*s^8 - 2553*s^7 + 2296*s^6 - 1095*s^5 + 480*s^4 - 686*s^3 + 369*s^2 - 84*s) * r^5 +
    (-s^12 + 21*s^11 - 165*s^10 + 650*s^9 - 1530*s^8 + 2562*s^7 - 2957*s^6 + 2046*s^5 - 780*s^4 + 415*s^3 - 171*s^2 + 36*s) * r^4 +
    (-s^12 + 15*s^11 - 66*s^10 + 84*s^9 + 45*s^8 - 402*s^7 + 833*s^6 - 837*s^5 + 351*s^4 - 145*s^3 + 48*s^2 - 9*s) * r^3 +
    (-s^12 + 9*s^11 - 13*s^10 + s^9 + 24*s^8 - 28*s^7 - 42*s^6 + 126*s^5 - 56*s^4 + 21*s^3 - 6*s^2 + s) * r^2 +
    (-s^12 + 3*s^11 - 6*s^10 + 10*s^9 - 15*s^8 + 21*s^7 - 21*s^6) * r +
    (s^6)

private theorem factor23 : psi r s 23 = r^176 * (r - 1)^211 * s^198 * (raw23 r s) := by
  have residual : 1 * (raw13 r s) * (raw11 r s)^3 - r * s * (raw10 r s) * (raw12 r s)^3 = 1 * (raw23 r s) := by
    unfold raw10 raw11 raw12 raw13 raw23
    ring
  have h := congrArg (Polynomial.eval (0 : R)) ((rawCurve r s).preΨ'_odd 9)
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, show Even 9 ↔ False by decide, ite_true, ite_false] at h
  change psi r s 23 = _ at h
  rw [h]
  simp only [factor10 r s, factor11 r s, factor12 r s, factor13 r s, factorTwoSq r s]
  calc
    _ = r^176 * (r - 1)^211 * s^198 * (1 * (raw13 r s) * (raw11 r s)^3 - r * s * (raw10 r s) * (raw12 r s)^3) := by
      generalize r - 1 = z
      ring
    _ = _ := by rw [residual]; ring

section Field
open scoped IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]

/-- Sutherland's raw level-17 equation, monic of degree 5 in the first parameter. -/
def tate17Polynomial (t : R) : R[X] :=
  X^5 +
    C (-t^6 + 9*t^5 - 31*t^4 + 50*t^3 - 39*t^2 + 10*t - 3) * X^4 +
    C (-t^6 + 3*t^5 + 12*t^4 - 46*t^3 + 54*t^2 - 15*t + 3) * X^3 +
    C (-t^6 - 3*t^5 + 9*t^4 + t^3 - 21*t^2 + 6*t - 1) * X^2 +
    C (t^7 - 3*t^6 + 6*t^5 - 10*t^4 + 11*t^3) * X +
    C (-t^3)

private theorem tate17_eval {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (x : B) (t : A) : aeval x (tate17Polynomial t) = raw17 x (algebraMap A B t) := by
  norm_num [tate17Polynomial,raw17,map_ofNat]

omit [DecidableEq Ω] in
private theorem tate17_monic (t : Ω) : (tate17Polynomial t).Monic := by
  unfold tate17Polynomial
  monicity!

omit [DecidableEq Ω] in
private theorem tate17_degree (t : Ω) : (tate17Polynomial t).natDegree ≤ 5 := by
  unfold tate17Polynomial
  compute_degree!

/-- A marked origin of exact order 17 gives a monic relation of degree at most
5 over the subfield generated by the second Tate parameter. -/
theorem exists_tate17_relation (r s : Ω) (hb : r*(r-1)*s ≠ 0) [(rawCurve r s).IsElliptic]
    (hns : (rawCurve r s).toAffine.Nonsingular 0 0)
    (hP : addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 hns) = 17) :
    ∃ f : Polynomial K⟮s⟯, f.Monic ∧ f.natDegree ≤ 5 ∧ aeval r f = 0 := by
  let t : K⟮s⟯ := IntermediateField.AdjoinSimple.gen K s
  refine ⟨tate17Polynomial t,tate17_monic t,tate17_degree t,?_⟩
  have H := preψ_zero_of_order_dvd_odd hns (n := 17) (by decide) (hP ▸ dvd_refl _)
  rw [WeierstrassCurve.preΨ_ofNat] at H
  change psi r s 17 = 0 at H
  rw [factor17] at H
  have hr : r ≠ 0 := by rintro rfl; simp at hb
  have hs : s ≠ 0 := by rintro rfl; simp at hb
  have hz : r-1 ≠ 0 := by intro h; simp [h] at hb
  have H' : raw17 r s = 0 := (mul_eq_zero.mp H).resolve_left (by positivity)
  have he : aeval r (tate17Polynomial t) = raw17 r s := by
    exact tate17_eval r t
  simp [he,H']

#print axioms exists_tate17_relation

/-- Sutherland's raw level-19 equation, monic of degree 6 in the first parameter. -/
def tate19Polynomial (t : R) : R[X] :=
  X^6 +
    C (-t^7 + 11*t^6 - 48*t^5 + 105*t^4 - 121*t^3 + 69*t^2 - 20*t - 1) * X^5 +
    C (-2*t^7 + 12*t^6 - 9*t^5 - 60*t^4 + 144*t^3 - 105*t^2 + 35*t) * X^4 +
    C (-3*t^7 + 3*t^6 + 21*t^5 - 30*t^4 - 41*t^3 + 51*t^2 - 21*t) * X^3 +
    C (t^9 - 6*t^8 + 21*t^7 - 50*t^6 + 66*t^5 - 31*t^4 + 25*t^3 - 18*t^2 + 7*t) * X^2 +
    C (3*t^6 - 15*t^5 + 10*t^4 - 6*t^3 + 3*t^2 - t) * X +
    C (t^6)

private theorem tate19_eval {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (x : B) (t : A) : aeval x (tate19Polynomial t) = -raw19 x (algebraMap A B t) := by
  norm_num [tate19Polynomial,raw19,map_ofNat]
  ring

omit [DecidableEq Ω] in
private theorem tate19_monic (t : Ω) : (tate19Polynomial t).Monic := by
  unfold tate19Polynomial
  monicity!

omit [DecidableEq Ω] in
private theorem tate19_degree (t : Ω) : (tate19Polynomial t).natDegree ≤ 6 := by
  unfold tate19Polynomial
  compute_degree!

/-- A marked origin of exact order 19 gives a monic relation of degree at most
6 over the subfield generated by the second Tate parameter. -/
theorem exists_tate19_relation (r s : Ω) (hb : r*(r-1)*s ≠ 0) [(rawCurve r s).IsElliptic]
    (hns : (rawCurve r s).toAffine.Nonsingular 0 0)
    (hP : addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 hns) = 19) :
    ∃ f : Polynomial K⟮s⟯, f.Monic ∧ f.natDegree ≤ 6 ∧ aeval r f = 0 := by
  let t : K⟮s⟯ := IntermediateField.AdjoinSimple.gen K s
  refine ⟨tate19Polynomial t,tate19_monic t,tate19_degree t,?_⟩
  have H := preψ_zero_of_order_dvd_odd hns (n := 19) (by decide) (hP ▸ dvd_refl _)
  rw [WeierstrassCurve.preΨ_ofNat] at H
  change psi r s 19 = 0 at H
  rw [factor19] at H
  have hr : r ≠ 0 := by rintro rfl; simp at hb
  have hs : s ≠ 0 := by rintro rfl; simp at hb
  have hz : r-1 ≠ 0 := by intro h; simp [h] at hb
  have H' : raw19 r s = 0 := (mul_eq_zero.mp H).resolve_left (by positivity)
  have he : aeval r (tate19Polynomial t) = -raw19 r s := by
    exact tate19_eval r t
  simp [he,H']

#print axioms exists_tate19_relation

/-- Sutherland's raw level-23 equation, monic of degree 9 in the first parameter. -/
def tate23Polynomial (t : R) : R[X] :=
  X^9 +
    C (-t^9 + 15*t^8 - 94*t^7 + 319*t^6 - 636*t^5 + 756*t^4 - 520*t^3 + 189*t^2 - 35*t - 2) * X^8 +
    C (-4*t^9 + 39*t^8 - 120*t^7 + 28*t^6 + 597*t^5 - 1341*t^4 + 1256*t^3 - 525*t^2 + 105*t + 1) * X^7 +
    C (-10*t^9 + 45*t^8 + 24*t^7 - 357*t^6 + 324*t^5 + 570*t^4 - 1130*t^3 + 576*t^2 - 126*t) * X^6 +
    C (t^13 - 14*t^12 + 93*t^11 - 370*t^10 + 970*t^9 - 1827*t^8 + 2553*t^7 - 2296*t^6 + 1095*t^5 - 480*t^4 + 686*t^3 - 369*t^2 + 84*t) * X^5 +
    C (t^12 - 21*t^11 + 165*t^10 - 650*t^9 + 1530*t^8 - 2562*t^7 + 2957*t^6 - 2046*t^5 + 780*t^4 - 415*t^3 + 171*t^2 - 36*t) * X^4 +
    C (t^12 - 15*t^11 + 66*t^10 - 84*t^9 - 45*t^8 + 402*t^7 - 833*t^6 + 837*t^5 - 351*t^4 + 145*t^3 - 48*t^2 + 9*t) * X^3 +
    C (t^12 - 9*t^11 + 13*t^10 - t^9 - 24*t^8 + 28*t^7 + 42*t^6 - 126*t^5 + 56*t^4 - 21*t^3 + 6*t^2 - t) * X^2 +
    C (t^12 - 3*t^11 + 6*t^10 - 10*t^9 + 15*t^8 - 21*t^7 + 21*t^6) * X +
    C (-t^6)

private theorem tate23_eval {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (x : B) (t : A) : aeval x (tate23Polynomial t) = -raw23 x (algebraMap A B t) := by
  norm_num [tate23Polynomial,raw23,map_ofNat]
  ring

omit [DecidableEq Ω] in
private theorem tate23_monic (t : Ω) : (tate23Polynomial t).Monic := by
  unfold tate23Polynomial
  monicity!

omit [DecidableEq Ω] in
private theorem tate23_degree (t : Ω) : (tate23Polynomial t).natDegree ≤ 9 := by
  unfold tate23Polynomial
  compute_degree!

/-- A marked origin of exact order 23 gives a monic relation of degree at most
9 over the subfield generated by the second Tate parameter. -/
theorem exists_tate23_relation (r s : Ω) (hb : r*(r-1)*s ≠ 0) [(rawCurve r s).IsElliptic]
    (hns : (rawCurve r s).toAffine.Nonsingular 0 0)
    (hP : addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 hns) = 23) :
    ∃ f : Polynomial K⟮s⟯, f.Monic ∧ f.natDegree ≤ 9 ∧ aeval r f = 0 := by
  let t : K⟮s⟯ := IntermediateField.AdjoinSimple.gen K s
  refine ⟨tate23Polynomial t,tate23_monic t,tate23_degree t,?_⟩
  have H := preψ_zero_of_order_dvd_odd hns (n := 23) (by decide) (hP ▸ dvd_refl _)
  rw [WeierstrassCurve.preΨ_ofNat] at H
  change psi r s 23 = 0 at H
  rw [factor23] at H
  have hr : r ≠ 0 := by rintro rfl; simp at hb
  have hs : s ≠ 0 := by rintro rfl; simp at hb
  have hz : r-1 ≠ 0 := by intro h; simp [h] at hb
  have H' : raw23 r s = 0 := (mul_eq_zero.mp H).resolve_left (by positivity)
  have he : aeval r (tate23Polynomial t) = -raw23 r s := by
    exact tate23_eval r t
  simp [he,H']

#print axioms exists_tate23_relation

end Field
end
end IgusaSchweizer
