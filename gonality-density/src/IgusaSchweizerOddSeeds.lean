import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # The low-degree Tate equations for Schweizer's small odd characteristics -/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace IgusaSchweizer

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

variable {R : Type*} [CommRing R]

private abbrev tate (b c : R) := WeierstrassCurve.tateNormalForm (1 - c) (-b)

private theorem tate_psi₂_sq (b c : R) : (tate b c).Ψ₂Sq.eval 0 = b ^ 2 := by
  simp [Ψ₂Sq]

private theorem tate_preψ₄ (b c : R) : (tate b c).preΨ₄.eval 0 = -(b ^ 4 * c) := by
  simp [preΨ₄]
  ring

private theorem tate_preψ₅ (b c : R) :
    ((tate b c).preΨ 5).eval 0 = b ^ 8 * (b - c) := by
  rw [show (5 : ℤ) = 2 * 2 + 1 by decide, preΨ_odd]
  norm_num [show Even (2 : ℤ) by decide, preΨ_four, preΨ_three, preΨ_two,
    preΨ_one, Ψ₃, tate_psi₂_sq, tate_preψ₄]
  ring

private theorem tate_preψ₆ (b c : R) :
    ((tate b c).preΨ 6).eval 0 = -(b ^ 11 * (b - c - c ^ 2)) := by
  rw [show (6 : ℤ) = 2 * 3 by decide, preΨ_even]
  norm_num [preΨ_four, preΨ_three, preΨ_two, Ψ₃, tate_preψ₄, tate_preψ₅]
  ring

private theorem tate_preψ₇ (b c : R) :
    ((tate b c).preΨ 7).eval 0 = b ^ 16 * (c ^ 3 + b * c - b ^ 2) := by
  rw [show (7 : ℤ) = 2 * 3 + 1 by decide, preΨ_odd]
  norm_num [show ¬ Even (3 : ℤ) by decide, preΨ_four, preΨ_three, preΨ_two,
    Ψ₃, tate_psi₂_sq, tate_preψ₄, tate_preψ₅]
  ring

private theorem tate_preψ₈ (b c : R) :
    ((tate b c).preΨ 8).eval 0 = b ^ 20 * c * (2 * b ^ 2 - b * c ^ 2 - 3 * b * c + c ^ 2) := by
  rw [show (8 : ℤ) = 2 * 4 by decide, preΨ_even]
  norm_num [preΨ_four, preΨ_three, preΨ_two, Ψ₃, tate_preψ₄, tate_preψ₅, tate_preψ₆]
  ring

private def equationEleven (r s : R) : R :=
  r ^ 2 - r * s ^ 3 + 3 * r * s ^ 2 - 4 * r * s + s

private def equationThirteen (r s : R) : R :=
  r ^ 3 - r ^ 2 * s ^ 4 + 5 * r ^ 2 * s ^ 3 - 9 * r ^ 2 * s ^ 2 +
    4 * r ^ 2 * s - 2 * r ^ 2 - r * s ^ 3 + 6 * r * s ^ 2 - 3 * r * s + r - s ^ 3

private theorem tate_preψ₁₁_aux (b c : R) :
    ((tate b c).preΨ 11).eval 0 = b ^ 40 *
      ((c ^ 3 + b * c - b ^ 2) * (b - c) ^ 3 - b * c * (b - c - c ^ 2) ^ 3) := by
  rw [show (11 : ℤ) = 2 * 5 + 1 by decide, preΨ_odd]
  norm_num [show ¬ Even (5 : ℤ) by decide, preΨ_four, tate_psi₂_sq,
    tate_preψ₄, tate_preψ₅, tate_preψ₆, tate_preψ₇]
  ring

private theorem tate_preψ₁₁ (r s b c : R) (hb : b = r * c) (hc : c = s * (r - 1)) :
    ((tate b c).preΨ 11).eval 0 = b ^ 40 * (-(c ^ 5 * (r - 1) ^ 3 * equationEleven r s)) := by
  rw [tate_preψ₁₁_aux]
  congr 1
  rw [hb, hc]
  unfold equationEleven
  ring

private theorem tate_preψ₁₃_aux (b c : R) :
    ((tate b c).preΨ 13).eval 0 = b ^ 56 *
      (-(b * c * (2 * b ^ 2 - b * c ^ 2 - 3 * b * c + c ^ 2) * (b - c - c ^ 2) ^ 3) -
        (b - c) * (c ^ 3 + b * c - b ^ 2) ^ 3) := by
  rw [show (13 : ℤ) = 2 * 6 + 1 by decide, preΨ_odd]
  norm_num [show Even (6 : ℤ) by decide, tate_psi₂_sq,
    tate_preψ₅, tate_preψ₆, tate_preψ₇, tate_preψ₈]
  ring

private theorem tate_preψ₁₃ (r s b c : R) (hb : b = r * c) (hc : c = s * (r - 1)) :
    ((tate b c).preΨ 13).eval 0 = b ^ 56 * (c ^ 7 * (r - 1) ^ 4 * equationThirteen r s) := by
  rw [tate_preψ₁₃_aux]
  congr 1
  rw [hb, hc]
  unfold equationThirteen
  ring

/-- The order-eleven equation, monic and quadratic in the first Tate parameter. -/
def tateElevenPolynomial (s : R) : R[X] :=
  X ^ 2 + C (-(s ^ 3) + 3 * s ^ 2 - 4 * s) * X + C s

/-- The order-thirteen equation, monic and cubic in the first Tate parameter. -/
def tateThirteenPolynomial (s : R) : R[X] :=
  X ^ 3 + C (-(s ^ 4) + 5 * s ^ 3 - 9 * s ^ 2 + 4 * s - 2) * X ^ 2 +
    C (-(s ^ 3) + 6 * s ^ 2 - 3 * s + 1) * X - C (s ^ 3)

private theorem tateElevenPolynomial_eval (r s : R) :
    (tateElevenPolynomial s).eval r = equationEleven r s := by
  simp only [tateElevenPolynomial, equationEleven, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

private theorem tateThirteenPolynomial_eval (r s : R) :
    (tateThirteenPolynomial s).eval r = equationThirteen r s := by
  simp only [tateThirteenPolynomial, equationThirteen, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

section Field

variable {F : Type*} [Field F]

private theorem tateElevenPolynomial_coeff_two (s : F) :
    (tateElevenPolynomial s).coeff 2 = 1 := by
  simp only [tateElevenPolynomial, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

private theorem tateThirteenPolynomial_coeff_three (s : F) :
    (tateThirteenPolynomial s).coeff 3 = 1 := by
  simp only [tateThirteenPolynomial, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X,
    coeff_C_mul_X_pow, coeff_C]
  norm_num

theorem tateElevenPolynomial_natDegree (s : F) :
    (tateElevenPolynomial s).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [tateElevenPolynomial, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · simp [tateElevenPolynomial_coeff_two]

theorem tateThirteenPolynomial_natDegree (s : F) :
    (tateThirteenPolynomial s).natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [tateThirteenPolynomial, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X,
      coeff_C_mul_X_pow, coeff_C]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega]
  · simp [tateThirteenPolynomial_coeff_three]

theorem tateElevenPolynomial_monic (s : F) : (tateElevenPolynomial s).Monic := by
  rw [Monic, leadingCoeff, tateElevenPolynomial_natDegree]
  exact tateElevenPolynomial_coeff_two s

theorem tateThirteenPolynomial_monic (s : F) : (tateThirteenPolynomial s).Monic := by
  rw [Monic, leadingCoeff, tateThirteenPolynomial_natDegree]
  exact tateThirteenPolynomial_coeff_three s

variable [DecidableEq F]

private theorem order_dvd_of_preψ_zero {W : WeierstrassCurve F} [W.IsElliptic]
    (hW : W.toAffine.Nonsingular 0 0) {n : ℕ} (h : (W.preΨ (n : ℤ)).eval 0 = 0) :
    addOrderOf (Point.some 0 0 hW) ∣ n := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  apply zsmul_fromAffine_eq_zero_iff.mp
  apply (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero hW (n : ℤ)).mp
  rw [ΨSq, eval_mul, eval_pow, h, zero_pow (by decide : 2 ≠ 0), zero_mul]

/-- The odd division polynomial vanishes at the affine origin when its index
is divisible by the point's order. -/
theorem preψ_zero_of_order_dvd_odd {W : WeierstrassCurve F} [W.IsElliptic]
    (hW : W.toAffine.Nonsingular 0 0) {n : ℕ} (hn : ¬ Even (n : ℤ))
    (h : addOrderOf (Point.some 0 0 hW) ∣ n) :
    (W.preΨ (n : ℤ)).eval 0 = 0 := by
  apply (W.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd hn hW).mpr
  exact zsmul_fromAffine_eq_zero_iff.mpr (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)

/-- A Tate point whose order divides neither four nor five admits the two
Tate parameters with nonzero denominators. -/
theorem tateParameters_of_order {b c : F} [(tate b c).IsElliptic] (_hb : b ≠ 0)
    (hW : (tate b c).toAffine.Nonsingular 0 0) (n : ℕ) (hn4 : ¬ n ∣ 4) (hn5 : ¬ n ∣ 5)
    (hord : addOrderOf (Point.some 0 0 hW) = n) :
    ∃ r s, b = r * c ∧ c = s * (r - 1) ∧ c ≠ 0 ∧ r - 1 ≠ 0 := by
  have hc : c ≠ 0 := by
    intro he
    apply hn4
    rw [← hord]
    apply order_dvd_of_preψ_zero hW
    simp [tate_preψ₄, he]
  have hbc : b - c ≠ 0 := by
    intro he
    apply hn5
    rw [← hord]
    apply order_dvd_of_preψ_zero hW
    simp [tate_preψ₅, he]
  let r := b / c
  have hr : r - 1 ≠ 0 := by
    dsimp [r]
    rw [div_sub_one hc]
    exact div_ne_zero hbc hc
  refine ⟨r, c / (r - 1), ?_, ?_, hc, hr⟩
  · exact ((div_mul_cancel₀ _ hc) : b / c * c = b).symm
  · exact (div_mul_cancel₀ _ hr).symm

/-- An exact order-eleven point at the Tate origin forces the quadratic
relation for the two Tate parameters. -/
theorem exists_tateEleven_parameters {b c : F} [(tate b c).IsElliptic] (hb : b ≠ 0)
    (hW : (tate b c).toAffine.Nonsingular 0 0)
    (hord : addOrderOf (Point.some 0 0 hW) = 11) :
    ∃ r s, b = r * (s * (r - 1)) ∧ c = s * (r - 1) ∧
      (tateElevenPolynomial s).eval r = 0 := by
  obtain ⟨r, s, hbr, hcs, hc, hr⟩ := tateParameters_of_order hb hW 11
    (by decide) (by decide) hord
  have h := preψ_zero_of_order_dvd_odd hW (n := 11) (by decide) (hord.symm ▸ dvd_refl 11)
  change ((tate b c).preΨ 11).eval 0 = 0 at h
  rw [tate_preψ₁₁ r s b c hbr hcs] at h
  have he : equationEleven r s = 0 := by
    by_contra hne
    exact (mul_ne_zero (pow_ne_zero _ hb)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hr)) hne))) h
  exact ⟨r, s, hbr.trans (congrArg (r * ·) hcs), hcs, (tateElevenPolynomial_eval r s).trans he⟩

/-- An exact order-thirteen point at the Tate origin forces the cubic
relation for the two Tate parameters. -/
theorem exists_tateThirteen_parameters {b c : F} [(tate b c).IsElliptic] (hb : b ≠ 0)
    (hW : (tate b c).toAffine.Nonsingular 0 0)
    (hord : addOrderOf (Point.some 0 0 hW) = 13) :
    ∃ r s, b = r * (s * (r - 1)) ∧ c = s * (r - 1) ∧
      (tateThirteenPolynomial s).eval r = 0 := by
  obtain ⟨r, s, hbr, hcs, hc, hr⟩ := tateParameters_of_order hb hW 13
    (by decide) (by decide) hord
  have h := preψ_zero_of_order_dvd_odd hW (n := 13) (by decide) (hord.symm ▸ dvd_refl 13)
  change ((tate b c).preΨ 13).eval 0 = 0 at h
  rw [tate_preψ₁₃ r s b c hbr hcs] at h
  have he : equationThirteen r s = 0 := by
    by_contra hne
    exact (mul_ne_zero (pow_ne_zero _ hb)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hr)) hne)) h
  exact ⟨r, s, hbr.trans (congrArg (r * ·) hcs), hcs, (tateThirteenPolynomial_eval r s).trans he⟩

open scoped IntermediateField

variable {K : Type*} [Field K] [Algebra K F]

private abbrev parameterCurve (r s : F) :=
  WeierstrassCurve.tateNormalForm (1 - (r - 1) * s) (-(r * (r - 1) * s))

/-- The order-eleven Tate origin gives a quadratic monic relation over the
subfield generated by the second parameter. -/
theorem exists_tate11_relation (r s : F) (hb : r * (r - 1) * s ≠ 0)
    [(parameterCurve r s).IsElliptic]
    (hns : (parameterCurve r s).toAffine.Nonsingular 0 0)
    (hP : addOrderOf (Point.some 0 0 hns) = 11) :
    ∃ f : Polynomial K⟮s⟯, f.Monic ∧ f.natDegree ≤ 2 ∧ aeval r f = 0 := by
  let b := r * (r - 1) * s
  let c := (r - 1) * s
  have hbr : b = r * c := mul_assoc _ _ _
  have hcs : c = s * (r - 1) := mul_comm _ _
  have hc : c ≠ 0 := by
    intro h
    exact hb (show b = 0 by rw [hbr, h, mul_zero])
  have hr : r - 1 ≠ 0 := by
    intro h
    exact hb (show r * (r - 1) * s = 0 by rw [h, mul_zero, zero_mul])
  have h := preψ_zero_of_order_dvd_odd hns (n := 11) (by decide) (hP.symm ▸ dvd_refl 11)
  change ((tate b c).preΨ 11).eval 0 = 0 at h
  rw [tate_preψ₁₁ r s b c hbr hcs] at h
  have he : equationEleven r s = 0 := by
    by_contra hne
    exact (mul_ne_zero (pow_ne_zero _ hb)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hr)) hne))) h
  let t : K⟮s⟯ := IntermediateField.AdjoinSimple.gen K s
  refine ⟨tateElevenPolynomial t, tateElevenPolynomial_monic t,
    (tateElevenPolynomial_natDegree t).le, ?_⟩
  have hea : aeval r (tateElevenPolynomial t) = equationEleven r s := by
    simp only [tateElevenPolynomial, equationEleven, map_add, map_sub, map_mul, map_pow,
      map_neg, map_ofNat, aeval_C, aeval_X, t, IntermediateField.AdjoinSimple.algebraMap_gen]
    ring
  exact hea.trans he

/-- The order-thirteen Tate origin gives a cubic monic relation over the
subfield generated by the second parameter. -/
theorem exists_tate13_relation (r s : F) (hb : r * (r - 1) * s ≠ 0)
    [(parameterCurve r s).IsElliptic]
    (hns : (parameterCurve r s).toAffine.Nonsingular 0 0)
    (hP : addOrderOf (Point.some 0 0 hns) = 13) :
    ∃ f : Polynomial K⟮s⟯, f.Monic ∧ f.natDegree ≤ 3 ∧ aeval r f = 0 := by
  let b := r * (r - 1) * s
  let c := (r - 1) * s
  have hbr : b = r * c := mul_assoc _ _ _
  have hcs : c = s * (r - 1) := mul_comm _ _
  have hc : c ≠ 0 := by
    intro h
    exact hb (show b = 0 by rw [hbr, h, mul_zero])
  have hr : r - 1 ≠ 0 := by
    intro h
    exact hb (show r * (r - 1) * s = 0 by rw [h, mul_zero, zero_mul])
  have h := preψ_zero_of_order_dvd_odd hns (n := 13) (by decide) (hP.symm ▸ dvd_refl 13)
  change ((tate b c).preΨ 13).eval 0 = 0 at h
  rw [tate_preψ₁₃ r s b c hbr hcs] at h
  have he : equationThirteen r s = 0 := by
    by_contra hne
    exact (mul_ne_zero (pow_ne_zero _ hb)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hr)) hne)) h
  let t : K⟮s⟯ := IntermediateField.AdjoinSimple.gen K s
  refine ⟨tateThirteenPolynomial t, tateThirteenPolynomial_monic t,
    (tateThirteenPolynomial_natDegree t).le, ?_⟩
  have hea : aeval r (tateThirteenPolynomial t) = equationThirteen r s := by
    simp only [tateThirteenPolynomial, equationThirteen, map_add, map_sub, map_mul, map_pow,
      map_neg, map_ofNat, map_one, aeval_C, aeval_X, t, IntermediateField.AdjoinSimple.algebraMap_gen]
    ring
  exact hea.trans he

end Field

#print axioms tate_preψ₁₁
#print axioms tate_preψ₁₃
#print axioms tateParameters_of_order
#print axioms preψ_zero_of_order_dvd_odd
#print axioms exists_tateEleven_parameters
#print axioms exists_tateThirteen_parameters
#print axioms exists_tate11_relation
#print axioms exists_tate13_relation

end
end IgusaSchweizer
