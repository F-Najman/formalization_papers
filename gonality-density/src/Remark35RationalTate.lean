import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The fifth multiple in the marked Tate normal form used for the level-25 equation. -/

open WeierstrassCurve Polynomial TauCeti

namespace Remark35Rational

noncomputable section

abbrev tateA {F : Type*} [Field F] (r s : F) := 1 - s * (r - 1)
abbrev tateB {F : Type*} [Field F] (r s : F) := -(r * s * (r - 1))
abbrev xFive {F : Type*} [Field F] (r s : F) := r*s*(s-1)
abbrev tateCurve {F : Type*} [Field F] (r s : F) := tateNormalForm (tateA r s) (tateB r s)

section Multiples

variable {F : Type*} [Field F] [DecidableEq F] (r s : F)

private theorem affine_add_coordinates {W : WeierstrassCurve.Affine F}
    {x₁ x₂ y₁ y₂ x₃ y₃ m : F} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) (hm : W.slope x₁ x₂ y₁ y₂ = m)
    (hx : W.addX x₁ x₂ m = x₃) (hy : W.addY x₁ x₂ y₁ m = y₃) :
    ∃ h₃ : W.Nonsingular x₃ y₃, Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = .some _ _ h₃ := by
  subst x₃
  subst y₃
  rw [Affine.Point.add_some hxy]
  subst m
  exact ⟨_, rfl⟩

private theorem fifth_multiple (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) :
    let h₀ := nonsingular_tateNormalForm_zero (tateA r s)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1)))
    let W := (tateCurve r s).toAffine
    let P : W.Point := .some 0 0 h₀
    ∃ h₅ : W.Nonsingular (xFive r s) (r*s^2*(r-s)),
      (5 : ℕ) • P = .some _ _ h₅ := by
  dsimp only
  let W := (tateCurve r s).toAffine
  let B := r*s*(r-1)
  let c := s*(r-1)
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1)
  have hc : c ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr hr1)
  have hBc : B-c ≠ 0 := by
    have hb : B-c = s*(r-1)^2 := by dsimp [B,c]; ring
    rw [hb]
    exact mul_ne_zero hs (pow_ne_zero _ (sub_ne_zero.mpr hr1))
  have h₀ : W.Nonsingular 0 0 := nonsingular_tateNormalForm_zero (tateA r s) (neg_ne_zero.mpr hB)
  have h₀' : (0 : F) ≠ W.negY 0 0 := by
    simpa [Affine.negY, W, B] using hB.symm
  have hm₂ : W.slope 0 0 0 0 = 0 := by
    rw [Affine.slope_of_Y_ne rfl h₀']
    simp [W]
  have hx₂ : W.addX 0 0 0 = B := by simp [Affine.addX, W, B]
  have hy₂ : W.addY 0 0 0 0 = B*c := by
    simp [Affine.addY, Affine.negAddY, Affine.negY, W, B, c]
    ring
  obtain ⟨h₂, hadd₂⟩ := affine_add_coordinates h₀ h₀ (fun h ↦ h₀' h.2) hm₂ hx₂ hy₂
  let P : W.Point := .some 0 0 h₀
  let Q : W.Point := .some B (B*c) h₂
  have h₂P : (2 : ℕ) • P = Q := by rw [two_nsmul]; exact hadd₂
  have hm₃ : W.slope 0 B 0 (B*c) = c := by
    rw [Affine.slope_of_X_ne hB.symm]
    field_simp
    ring
  have hx₃ : W.addX 0 B c = c := by
    simp [Affine.addX, W, B, c]
    ring
  have hy₃ : W.addY 0 B 0 c = B-c := by
    simp [Affine.addY, Affine.negAddY, Affine.negY, W, B, c]
    ring
  obtain ⟨h₃, hadd₃⟩ := affine_add_coordinates h₀ h₂ (fun h ↦ hB.symm h.1) hm₃ hx₃ hy₃
  let R : W.Point := .some c (B-c) h₃
  have h₃P : (3 : ℕ) • P = R := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul, h₂P]
    exact hadd₃
  have hm₅ : W.slope B c (B*c) (B-c) = r*s-1 := by
    rw [Affine.slope_of_X_ne (sub_ne_zero.mp hBc)]
    dsimp [B, c] at hBc ⊢
    field_simp
  have hx₅ : W.addX B c (r*s-1) = xFive r s := by
    simp [Affine.addX, W, B, c]
    ring
  have hy₅ : W.addY B c (B*c) (r*s-1) = r*s^2*(r-s) := by
    simp [Affine.addY, Affine.negAddY, Affine.negY, W, B, c]
    ring
  obtain ⟨h₅, hadd₅⟩ := affine_add_coordinates h₂ h₃ (fun h ↦ hBc (sub_eq_zero.mpr h.1)) hm₅ hx₅ hy₅
  refine ⟨h₅, ?_⟩
  change (5 : ℕ) • P = _
  rw [show (5 : ℕ) = 2+3 from rfl, add_nsmul, h₂P, h₃P]
  exact hadd₅


/-- The abscissa of the sixth multiple of the marked point. -/
abbrev xSix (r s : F) : F := s*(r-1)*(r-s)/(s-1)^2

/-- The ordinate of the sixth multiple of the marked point. -/
abbrev ySix (r s : F) : F := s^2*(r-1)^2*(r*s-2*r+1)/(s-1)^3

theorem sixth_multiple (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) (hs1 : s ≠ 1) :
    let h₀ := nonsingular_tateNormalForm_zero (tateA r s)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1)))
    let W := (tateCurve r s).toAffine
    let P : W.Point := .some 0 0 h₀
    ∃ h₆ : W.Nonsingular (xSix r s) (ySix r s), (6 : ℕ) • P = .some _ _ h₆ := by
  dsimp only
  let W := (tateCurve r s).toAffine
  let h₀ : W.Nonsingular 0 0 := nonsingular_tateNormalForm_zero (tateA r s)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1)))
  let P : W.Point := .some 0 0 h₀
  obtain ⟨h₅,h5⟩ := fifth_multiple r s hr hs hr1
  let x := xFive r s
  let y := r*s^2*(r-s)
  let m := s*(r-s)/(s-1)
  have hx : x ≠ 0 := mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hs1)
  have hm : W.slope 0 x 0 y = m := by
    rw [Affine.slope_of_X_ne hx.symm]
    dsimp [x,y,m]
    field_simp [hr,hs,sub_ne_zero.mpr hs1]
    ring
  have hX : W.addX 0 x m = xSix r s := by
    simp [W,x,m,Affine.addX]
    field_simp [sub_ne_zero.mpr hs1]
    ring
  have hY : W.addY 0 x 0 m = ySix r s := by
    rw [Affine.addY, Affine.negAddY, hX]
    simp [W,m,Affine.negY]
    field_simp [sub_ne_zero.mpr hs1]
    ring
  obtain ⟨h₆,hadd⟩ := affine_add_coordinates h₀ h₅ (fun h ↦ hx.symm h.1) hm hX hY
  refine ⟨h₆, ?_⟩
  change (6 : ℕ) • P = _
  rw [show (6 : ℕ) = 1+5 from rfl, add_nsmul, one_nsmul, show (5 : ℕ) • P = .some x y h₅ from h5]
  exact hadd

/-- The nonzero fifth multiple has order five when the fifth division polynomial vanishes at
its explicit abscissa. -/
theorem tate_exact_order_25 (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1)
    (hell : (tateCurve r s).IsElliptic) (hψ : ((tateCurve r s).preΨ 5).eval (xFive r s) = 0) :
    (tateA r s, tateB r s) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F 25 := by
  have hb : tateB r s ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1))
  let h₀ := nonsingular_tateNormalForm_zero (tateA r s) hb
  let W := tateCurve r s
  let P : W.toAffine.Point := .some 0 0 h₀
  obtain ⟨h₅, hm₅⟩ := fifth_multiple r s hr hs hr1
  have h5P : (5 : ℕ) • P ≠ 0 := by
    rw [show (5 : ℕ) • P = .some _ _ h₅ from hm₅]
    exact Affine.Point.some_ne_zero h₅
  have h5Q : (5 : ℤ) • (Affine.Point.some _ _ h₅) = 0 :=
    zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      ((W.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd (by decide : ¬ Even (5 : ℤ)) h₅).mp hψ)
  have h25P : (25 : ℕ) • P = 0 := by
    rw [show (25 : ℕ) = 5*5 from rfl, mul_smul, show (5 : ℕ) • P = .some _ _ h₅ from hm₅]
    exact_mod_cast h5Q
  have hN : addOrderOf P = 25 := by
    refine le_antisymm (Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h25P)) ?_
    have h := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
      (show addOrderOf P ∣ 5 ^ 2 from addOrderOf_dvd_of_nsmul_eq_zero h25P)
    obtain ⟨n, hn, ho⟩ := h
    interval_cases n
    · have hP1 : (1 : ℕ) • P = 0 := by simpa [ho] using addOrderOf_nsmul_eq_zero P
      have hp : P = 0 := by rwa [one_nsmul] at hP1
      exact (h5P (by simp [hp])).elim
    · exact (h5P (by simpa [ho] using addOrderOf_nsmul_eq_zero P)).elim
    · exact ho.ge
  exact ⟨hb, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨hell, hN⟩⟩

end Multiples

#print axioms tate_exact_order_25

end
end Remark35Rational
