import TwoPowerIsogenyOrbit
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Geometric fibres of the dyadic level-lowering map in Section 5

The lifts of a marking of order 37 on a fixed elliptic curve form a translate
of the exact-order part of its two-power torsion. The order-37 marking
rigidifies the curve, so this also counts the geometric modular fibre.
-/

open GonalityTwoPowerOrbit
open WeierstrassCurve

namespace GonalitySectionFive

private noncomputable def exactOrderLiftsEquiv {G : Type*} [AddCommGroup G]
    {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) {P : G} (hP : addOrderOf P = a) :
    {Q : G // addOrderOf Q = a * b ∧ b • Q = P} ≃
      ElementsOfOrder (AddSubgroup.torsionBy G (b : ℤ)) b := by
  let D := AddSubgroup.zmultiples P
  let p : D := ⟨P, AddSubgroup.mem_zmultiples P⟩
  have hD : Nat.card D = a := (Nat.card_zmultiples P).trans hP
  have hbij : Function.Bijective (fun x : D ↦ b • x) :=
    Nat.Coprime.nsmul_right_bijective (hD ▸ hcop)
  let S : D := (hbij.surjective p).choose
  have hS : b • (S : G) = P :=
    congrArg Subtype.val (hbij.surjective p).choose_spec
  have hSd : addOrderOf (S : G) ∣ a := by
    rw [← hD, AddSubgroup.addOrderOf_coe S]
    exact addOrderOf_dvd_natCard S
  have hSo : addOrderOf (S : G) = a := by
    rw [← hP, ← hS]
    exact (Nat.Coprime.addOrderOf_nsmul (hcop.coprime_dvd_left hSd)).symm
  let T := AddSubgroup.torsionBy G (b : ℤ)
  have hT (t : T) : b • (t : G) = 0 := by
    have ht : (b : ℤ) • (t : G) = 0 := t.property
    simpa only [natCast_zsmul] using ht
  have ho (t : T) : addOrderOf ((S : G) + t) = a * addOrderOf t := by
    have hc : (addOrderOf (S : G)).Coprime (addOrderOf (t : G)) :=
      hSo ▸ hcop.coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero (hT t))
    rw [(AddCommute.all (S : G) (t : G)).addOrderOf_add_eq_mul_addOrderOf_of_coprime hc,
      hSo, AddSubgroup.addOrderOf_coe t]
  have ht (Q : {Q : G // addOrderOf Q = a * b ∧ b • Q = P}) :
      (Q.val - S : G) ∈ T := by
    change (b : ℤ) • (Q.val - S : G) = 0
    rw [natCast_zsmul, smul_sub, Q.property.2, hS, sub_self]
  refine
    { toFun := fun Q ↦ ⟨⟨Q.val - S, ht Q⟩, ?_⟩
      invFun := fun t ↦ ⟨S.val + t.val.val, ?_⟩
      left_inv := fun Q ↦ Subtype.ext (by
        change (S : G) + (Q.val - S) = Q.val
        rw [add_comm, sub_add_cancel])
      right_inv := fun t ↦ Subtype.ext (Subtype.ext (by
        change (S : G) + t.val.val - S = t.val.val
        rw [add_comm (S : G), add_sub_cancel_right])) }
  · rename_i Q
    apply Nat.mul_left_cancel ha
    rw [← ho]
    have h : (S : G) + (Q.val - S) = Q.val := by rw [add_comm, sub_add_cancel]
    exact (congrArg addOrderOf h).trans Q.property.1
  · rename_i t
    refine ⟨(ho t.val).trans (congrArg (a * ·) t.property), ?_⟩
    rw [smul_add, hS, hT, add_zero]

/-- For coprime levels the number of lifts of a marking is the number of primitive
vectors modulo the level multiplier. -/
theorem natCard_coprimeMarkingLifts {F : Type*} [Field F] [IsSepClosed F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] {a d : ℕ}
    (ha : 0 < a) (hcop : a.Coprime d) (hchar : (d : F) ≠ 0)
    {P : W.toAffine.Point} (hP : addOrderOf P = a) :
    Nat.card {Q : W.toAffine.Point // addOrderOf Q = a*d ∧ d • Q = P} =
      Nat.card (ElementsOfOrder (ZMod d × ZMod d) d) := by
  rw [Nat.card_congr (exactOrderLiftsEquiv ha hcop hP)]
  obtain ⟨e⟩ : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (d : ℤ) ≃+
      ZMod d × ZMod d) := by
    convert W.torsion_addEquiv_prod d hchar
  exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x ↦ by
    change addOrderOf x = d ↔ addOrderOf (e x) = d
    rw [e.addOrderOf_eq])

/-- Every exact-order 37 marking has exactly `3 * 4 ^ n` lifts of order
`37 * 2 ^ (n + 1)` on its geometric elliptic curve. -/
theorem natCard_geometricMarkingLifts {F : Type*} [Field F] [IsSepClosed F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] (n : ℕ)
    (hchar : ((2 ^ (n + 1) : ℕ) : F) ≠ 0)
    {P : W.toAffine.Point} (hP : addOrderOf P = 37) :
    Nat.card {Q : W.toAffine.Point // addOrderOf Q = 37 * 2 ^ (n + 1) ∧
      (2 ^ (n + 1) : ℕ) • Q = P} = 3 * 4 ^ n := by
  have hcop : Nat.Coprime 37 (2 ^ (n + 1)) := (by decide : Nat.Coprime 37 2).pow_right _
  rw [natCard_coprimeMarkingLifts W (by decide) hcop hchar hP, natCard_elementsOfOrder_twoPower_prod]
  norm_num [mul_assoc, ← mul_pow]

#print axioms natCard_geometricMarkingLifts

open AlgebraicGeometry CategoryTheory TauCeti
open TauCeti.AlgebraicGeometry.UniversalTate
open PointedWeierstrassCurve

section ModularPoints

universe u

variable {F : Type u} [Field F] [DecidableEq F]

/-- Geometric field points of the open modular curve as classes of pointed curves. -/
noncomputable def yOnePointedClass {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    (Spec (.of F) ⟶ yOne.{u} N) ≃
      MulAction.orbitRel.Quotient (VariableChange F) (exactOrder F N) :=
  (yOnePointsEquiv F N).trans (exactOrderQuotientEquivTateNormalForm F hN).symm

/-- Level lowering on the field-valued points of open modular curves. -/
noncomputable def lowerYOneLevelOnPoints {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N * M)]
    (hN : 4 ≤ N) (hNM : 4 ≤ N * M) (y : Spec (.of F) ⟶ yOne.{u} (N * M)) :
    Spec (.of F) ⟶ yOne.{u} N :=
  (yOnePointedClass hN).symm
    ((nsmulExactOrder N M).orbitRelQuotientMap (yOnePointedClass hNM y))

private def exactMark {N : ℕ} {W : WeierstrassCurve F} [W.IsElliptic]
    (P : W.toAffine.Point) (hP : addOrderOf P = N) : exactOrder F N :=
  ⟨⟨W, P⟩, (mem_exactOrder_iff _).mpr ⟨inferInstance, hP⟩⟩

private theorem pointedCurve_rigid (X : PointedWeierstrassCurve F) {a : ℕ} (ha : 4 ≤ a) (hX : addOrderOf X.point = a)
    {C : VariableChange F} (hC : C • X = X) : C = 1 := by
  have h₂ : 2 • X.point ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [hX]; omega)
  have h₃ : 3 • X.point ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [hX]; omega)
  obtain ⟨hb, A, hA, hu⟩ := existsUnique_smul_eq_tateNormalForm X h₂ h₃
  have hAC : (A * C) • X = tateNormalForm X.tateNormalFormCoeffs.1 hb := by
    rw [mul_smul, hC, hA]
  exact mul_left_cancel ((hu _ hAC).trans (mul_one A).symm)

private noncomputable def markingLiftsEquivQuotientFiber {a M : ℕ} [NeZero a] [NeZero M] (ha : 4 ≤ a)
    {W : WeierstrassCurve F} [W.IsElliptic] {P : W.toAffine.Point} (hP : addOrderOf P = a) :
    {Q : W.toAffine.Point // addOrderOf Q = a * M ∧ M • Q = P} ≃
      {q : MulAction.orbitRel.Quotient (VariableChange F) (exactOrder F (a * M)) //
        (nsmulExactOrder a M).orbitRelQuotientMap q = ⟦exactMark P hP⟧} := by
  let f (Q : {Q : W.toAffine.Point // addOrderOf Q = a * M ∧ M • Q = P}) :
      {q : MulAction.orbitRel.Quotient (VariableChange F) (exactOrder F (a * M)) //
        (nsmulExactOrder a M).orbitRelQuotientMap q = ⟦exactMark P hP⟧} := by
    refine ⟨⟦exactMark Q.val Q.property.1⟧, ?_⟩
    rw [MulActionHom.orbitRelQuotientMap_mk]
    congr 1
    apply Subtype.ext
    change (⟨W, M • Q.val⟩ : PointedWeierstrassCurve F) = ⟨W, P⟩
    rw [Q.property.2]
  apply Equiv.ofBijective f
  constructor
  · intro Q Q' he
    have hq : (⟦exactMark Q.val Q.property.1⟧ :
        MulAction.orbitRel.Quotient (VariableChange F) (exactOrder F (a * M))) =
        ⟦exactMark Q'.val Q'.property.1⟧ := congrArg Subtype.val he
    obtain ⟨C, hC⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hq))
    have hC₀ := congrArg Subtype.val (congrArg (nsmulExactOrder a M) hC)
    rw [map_smul, SubMulAction.val_smul, val_nsmulExactOrder_apply, val_nsmulExactOrder_apply] at hC₀
    change C • (⟨W, M • Q'.val⟩ : PointedWeierstrassCurve F) = ⟨W, M • Q.val⟩ at hC₀
    rw [Q.property.2, Q'.property.2] at hC₀
    have hC₁ : C = 1 := pointedCurve_rigid _ ha hP hC₀
    rw [hC₁, one_smul] at hC
    have hQQ := congrArg Subtype.val hC
    exact Subtype.ext (PointedWeierstrassCurve.mk_inj.mp hQQ).symm
  · intro q
    obtain ⟨X, hX⟩ := Quotient.mk_surjective q.val
    have hq := q.property
    rw [← hX, MulActionHom.orbitRelQuotientMap_mk] at hq
    obtain ⟨C, hC⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hq.symm))
    have hC' : nsmulExactOrder a M (C • X) = exactMark P hP := by
      rw [map_smul, hC]
    have hW : (C • X).val.curve = W :=
      congrArg (fun x : exactOrder F a ↦ x.val.curve) hC'
    obtain ⟨Q, hQ⟩ := PointedWeierstrassCurve.exists_eq_mk (X := (C • X).val) hW
    have hQo : addOrderOf Q = a * M := by
      have ho := ((mem_exactOrder_iff _).mp (C • X).property).2
      rw [hQ] at ho
      exact ho
    have hQP : M • Q = P := by
      have hp := congrArg Subtype.val hC'
      rw [val_nsmulExactOrder_apply, hQ] at hp
      exact PointedWeierstrassCurve.mk_inj.mp hp
    refine ⟨⟨Q, hQo, hQP⟩, Subtype.ext ?_⟩
    change (⟦exactMark Q hQo⟧ :
      MulAction.orbitRel.Quotient (VariableChange F) (exactOrder F (a * M))) = q.val
    rw [← hX, show exactMark Q hQo = C • X from Subtype.ext hQ.symm]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨C, rfl⟩))

theorem four_le_dyadicLevel (n : ℕ) : 4 ≤ 37 * 2 ^ (n + 1) := by
  have h : 0 < 2 ^ (n + 1) := by positivity
  omega

/-- Rigidity of a marking of order at least four identifies its modular fibre
with the lifts on the fixed elliptic curve. -/
theorem natCard_yOneLevelFiber_of_markingCount {a d t : ℕ} [NeZero a] [NeZero d] [NeZero (a*d)]
    (ha : 4 ≤ a) (had : 4 ≤ a*d)
    (count : ∀ (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point), addOrderOf P = a →
      Nat.card {Q : W.toAffine.Point // addOrderOf Q = a*d ∧ d • Q = P} = t)
    (y : Spec (.of F) ⟶ yOne.{u} a) :
    Nat.card {x : Spec (.of F) ⟶ yOne.{u} (a*d) //
      lowerYOneLevelOnPoints (M := d) ha had x = y} = t := by
  let e := yOnePointedClass (F := F) ha
  let e' := yOnePointedClass (F := F) had
  obtain ⟨X, hX⟩ := Quotient.mk_surjective (e y)
  have hW := ((mem_exactOrder_iff _).mp X.property).1
  have hP := ((mem_exactOrder_iff _).mp X.property).2
  let _ : X.val.curve.IsElliptic := hW
  have hX' : e y = ⟦exactMark X.val.point hP⟧ := by
    rw [← hX]
    rfl
  have ef : {x : Spec (.of F) ⟶ yOne.{u} (a * d) //
      lowerYOneLevelOnPoints (M := d) ha had x = y} ≃
      {q : MulAction.orbitRel.Quotient (VariableChange F) (exactOrder F (a * d)) //
        (nsmulExactOrder a d).orbitRelQuotientMap q = ⟦exactMark X.val.point hP⟧} :=
    Equiv.subtypeEquiv e' fun x ↦ by
      rw [← hX', ← Equiv.symm_apply_eq]
      rfl
  exact (Nat.card_congr (ef.trans (markingLiftsEquivQuotientFiber ha hP).symm)).trans
    (count X.val.curve X.val.point hP)

/-- The geometric fibre over any point of `Y₁(37)` has exactly `3 * 4 ^ n` points. -/
theorem natCard_yOneDyadicLevelFiber [IsSepClosed F] (n : ℕ)
    (hchar : ((2 ^ (n + 1) : ℕ) : F) ≠ 0) (y : Spec (.of F) ⟶ yOne.{u} 37) :
    Nat.card {x : Spec (.of F) ⟶ yOne.{u} (37 * 2 ^ (n + 1)) //
      lowerYOneLevelOnPoints (M := 2 ^ (n + 1)) (by decide : 4 ≤ 37) (four_le_dyadicLevel n) x = y} =
      3 * 4 ^ n := by
  apply natCard_yOneLevelFiber_of_markingCount
  intro W _ P hP
  exact natCard_geometricMarkingLifts W n hchar hP

#print axioms natCard_yOneDyadicLevelFiber

end ModularPoints

end GonalitySectionFive
