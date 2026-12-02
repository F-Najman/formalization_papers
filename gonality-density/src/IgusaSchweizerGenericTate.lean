import IgusaArithmeticOrdinary
import IgusaOrdinaryFiber
import IgusaSchweizerOddSeeds
import IgusaSchweizerTateDescent
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Generic Tate parameters carrying a point of order p -/

open Polynomial TauCeti WeierstrassCurve WeierstrassCurve.Affine
open IgusaArithmetic

namespace IgusaSchweizer

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.decEq

private theorem exists_order_p_of_ordinary {F : Type*} [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact p.Prime] [ExpChar F p] (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) : ∃ P : W.toAffine.Point, addOrderOf P = p := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  have hp : p.Prime := Fact.out
  have hc : Nat.card T = p := by
    simpa only [pow_one] using IgusaOrdinaryFiber.card_torsion_of_ordinary p W
      (e := 1) one_ne_zero hp hW
  let : Finite T := Nat.finite_of_card_ne_zero (hc.trans_ne hp.ne_zero)
  let : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp (hc ▸ hp.one_lt)
  obtain ⟨P, hP⟩ := exists_ne (0 : T)
  have hPn : (P : W.toAffine.Point) ≠ 0 := fun h ↦ hP (Subtype.ext h)
  have hPp : p • (P : W.toAffine.Point) = 0 := by
    simpa only [natCast_zsmul] using (Submodule.mem_torsionBy_iff (p : ℤ) P.val).mp P.property
  exact ⟨P, addOrderOf_eq_prime hPp hPn⟩

private theorem tate_point_order_congr {F : Type*} [Field F] {a a' B B' : F}
    (ha : a = a') (hB : B = B') (h₁ : B ≠ 0) (h₂ : B' ≠ 0) :
    addOrderOf (PointedWeierstrassCurve.tateNormalForm a h₁).point =
      addOrderOf (PointedWeierstrassCurve.tateNormalForm a' h₂).point := by
  subst a'
  subst B'
  rfl

private theorem exists_rs_of_tate {K F : Type*} [Field K] [Field F] [Algebra K F]
    {p : ℕ} (hp : 7 ≤ p) {a B : F} (hB : B ≠ 0)
    [hW : (WeierstrassCurve.tateNormalForm a B).IsElliptic]
    (hj : Transcendental K (WeierstrassCurve.tateNormalForm a B).j)
    (hP : addOrderOf (PointedWeierstrassCurve.tateNormalForm a hB).point = p) :
    ∃ (r s : F) (hb : r * (r - 1) * s ≠ 0)
      (hE : (tateParameterCurve r s).IsElliptic),
      letI := hE
      Transcendental K (tateParameterCurve r s).j ∧ addOrderOf (tateParameterPoint r s hb) = p := by
  let b := -B
  let c := 1-a
  have hb₀ : b ≠ 0 := neg_ne_zero.mpr hB
  let : (WeierstrassCurve.tateNormalForm (1-c) (-b)).IsElliptic := by
    change (WeierstrassCurve.tateNormalForm (1-(1-a)) (-(-B))).IsElliptic
    simpa only [sub_sub_cancel, neg_neg] using hW
  let Q := PointedWeierstrassCurve.tateNormalForm (1-c) (neg_ne_zero.mpr hb₀)
  have hQ : addOrderOf Q.point = p :=
    (tate_point_order_congr (sub_sub_cancel (1 : F) a) (neg_neg B) _ hB).trans hP
  obtain ⟨r, s, hbr, hcr, _, _⟩ := tateParameters_of_order hb₀
    (nonsingular_tateNormalForm_zero (1-c) (neg_ne_zero.mpr hb₀)) p
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hQ
  have hcs : (r-1)*s = c := (mul_comm _ _).trans hcr.symm
  have hrs : r*(r-1)*s = b := by rw [mul_assoc, hcs, ← hbr]
  have ha : 1 - (r-1)*s = a := by rw [hcs, sub_sub_cancel]
  have hB' : -(r*(r-1)*s) = B := by rw [hrs, neg_neg]
  have hb : r*(r-1)*s ≠ 0 := hrs.trans_ne (neg_ne_zero.mpr hB)
  have hnew : (tateParameterCurve r s).IsElliptic := by
    unfold tateParameterCurve
    rw [ha, hB']
    exact hW
  refine ⟨r, s, hb, hnew, ?_, ?_⟩
  · simpa only [tateParameterCurve, ha, hB'] using hj
  · exact (tate_point_order_congr ha hB' (neg_ne_zero.mpr hb) hB).trans hP

/-- Over an algebraic closure of `K(t)`, there is an elliptic Tate normal form with
transcendental j-invariant and an affine origin of exact order `p`. It admits the
parameters `b = r(r-1)s` and `c = (r-1)s`. -/
theorem exists_genericTateParameters (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (hp : 7 ≤ p) :
    let F := AlgebraicClosure (RatFunc K)
    ∃ (r s : F) (hb : r * (r - 1) * s ≠ 0)
      (hE : (tateParameterCurve r s).IsElliptic),
      letI := hE
      Transcendental K (tateParameterCurve r s).j ∧ addOrderOf (tateParameterPoint r s hb) = p := by
  let F := AlgebraicClosure (RatFunc K)
  let : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let : ExpChar F p := .prime Fact.out
  let j₀ : F := algebraMap (RatFunc K) F RatFunc.X
  let W := WeierstrassCurve.ofJ j₀
  have hj : Transcendental K W.j := by
    change Transcendental K (WeierstrassCurve.ofJ j₀).j
    rw [ofJ_j]
    exact (transcendental_algebraMap_iff (algebraMap (RatFunc K) F).injective).mpr
      (RatFunc.transcendental_X (K := K))
  obtain ⟨P, hP⟩ := exists_order_p_of_ordinary p W (isOrdinary_of_transcendental_j W hj)
  let X : PointedWeierstrassCurve F := ⟨W, P⟩
  have h₂ : 2 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide : (2 : ℕ) ≠ 0)
    (hP ▸ (by omega : 2 < p))
  have h₃ : 3 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide : (3 : ℕ) ≠ 0)
    (hP ▸ (by omega : 3 < p))
  obtain ⟨hB, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm X h₂ h₃
  let a := X.tateNormalFormCoeffs.1
  let B := X.tateNormalFormCoeffs.2
  have hCW : C • W = WeierstrassCurve.tateNormalForm a B := congrArg PointedWeierstrassCurve.curve hC
  let : (WeierstrassCurve.tateNormalForm a B).IsElliptic := by
    rw [← hCW]
    infer_instance
  have hj' : Transcendental K (WeierstrassCurve.tateNormalForm a B).j := by
    simpa only [← hCW, variableChange_j] using hj
  have hP' : addOrderOf (PointedWeierstrassCurve.tateNormalForm a hB).point = p := by
    change addOrderOf (PointedWeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 hB).point = p
    rw [← hC, PointedWeierstrassCurve.addOrderOf_smul_point]
    exact hP
  exact exists_rs_of_tate hp hB hj' hP'

#print axioms exists_genericTateParameters

end
end IgusaSchweizer
