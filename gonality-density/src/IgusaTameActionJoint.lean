import IgusaTameActionSign
import Mathlib.GroupTheory.NoncommCoprod

/-! # The commuting tame and Igusa-unit actions -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction IgusaOrdinaryScheme
open scoped MatrixGroups

namespace IgusaTameAction

noncomputable section

universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hS n)]

/-- On the containing elliptic twist the unit action is multiplication by a representative. -/
@[reassoc] theorem residualUnit_subschemeι (u : (ZMod (p ^ (n + 1)))ˣ) :
    (residualUnit E p hS n u).left ≫ (primitiveIdeal E p hS n).subschemeι =
      (primitiveIdeal E p hS n).subschemeι ≫
        ((twist E p hS (n + 1)).mulBy (u.val.val : ℤ)).left := by
  let T := twist E p hS (n + 1)
  let i := (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom
  have hi := congrArg (fun t ↦ t.left) (residualUnit_comp E p hS n u)
  change (residualUnit E p hS n u).left ≫ toKernel E p hS n =
    toKernel E p hS n ≫ (kernelUnits E p hS (n + 1) u).asIso.hom.left at hi
  have hk : (kernelUnits E p hS (n + 1) u).asIso.hom ≫ i =
      i ≫ T.mulBy (u.val.val : ℤ) := by
    rw [kernelUnits_hom, kernelPower, MonObj.pow_comp, Category.id_comp,
      EllipticCurveGeom.comp_mulBy, zpow_natCast]
  have hk' : (kernelUnits E p hS (n + 1) u).asIso.hom.left ≫ i.left =
      i.left ≫ (T.mulBy (u.val.val : ℤ)).left := congrArg (fun t ↦ t.left) hk
  rw [← toKernel_comp_inclusion E p hS n, ← Category.assoc, hi, Category.assoc _ _ i.left,
    hk', ← Category.assoc, toKernel_comp_inclusion E p hS n]

/-- Every pointed change of base commutes with the unit action. -/
theorem primitiveProjection_residualUnit {a : S ⟶ S} (Q : FamilyPullback E E a)
    (u : (ZMod (p ^ (n + 1)))ˣ) :
    primitiveProjection Q p hS n ≫ (residualUnit E p hS n u).left =
      (residualUnit E p hS n u).left ≫ primitiveProjection Q p hS n := by
  let T := twist E p hS (n + 1)
  let q := Q.tower p hS (n + 1)
  let j := (primitiveIdeal E p hS n).subschemeι
  have hp : primitiveProjection Q p hS n ≫ j = j ≫ q.proj :=
    primitiveProjection_ι Q p hS n
  have hu : (residualUnit E p hS n u).left ≫ j = j ≫ (T.mulBy (u.val.val : ℤ)).left :=
    residualUnit_subschemeι E p hS n u
  apply (cancel_mono j).mp
  calc
    _ = j ≫ q.proj ≫ (T.mulBy (u.val.val : ℤ)).left := by
      rw [Category.assoc, hu, ← Category.assoc, hp, Category.assoc]
    _ = j ≫ (T.mulBy (u.val.val : ℤ)).left ≫ q.proj :=
      congrArg (j ≫ ·) (EllipticCurveGeom.mulBy_left_comp_of_isPullback
        q.cartesian q.zero (u.val.val : ℤ)).symm
    _ = _ := by
      rw [Category.assoc, hp, ← Category.assoc _ j q.proj, hu, Category.assoc]

private theorem val_negOne_add_one {m : ℕ} (hm : 0 < m) : (-1 : ZMod m).val + 1 = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [ZMod.val_neg_one]

/-- The Igusa unit `-1` induces the same elliptic negation on the primitive divisor. -/
@[reassoc] theorem residualUnit_negOne_subschemeι :
    let j := (primitiveIdeal E p hS n).subschemeι
    (residualUnit E p hS n (-1)).left ≫ j = j ≫ (twist E p hS (n + 1)).neg := by
  let T := twist E p hS (n + 1)
  let d := residualIncl E p hS n
  let i := (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom
  let x := d ≫ i
  have hx : x ^ (p ^ (n + 1)) = 1 := by
    have h := kernel_point_pow_eq_one E p hS (n + 1) d
    change (d ≫ i) ^ (p ^ (n + 1)) = 1
    rw [← MonObj.pow_comp, h, MonObj.one_comp]
  let u : (ZMod (p ^ (n + 1)))ˣ := -1
  have he : u.val.val + 1 = p ^ (n + 1) :=
    val_negOne_add_one (pow_pos (Fact.out : p.Prime).pos _)
  have hy : x ^ u.val.val = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rwa [← pow_succ, he]
  have hv : x ≫ T.mulBy (u.val.val : ℤ) = x ≫ T.mulBy (-1) := by
    rw [EllipticCurveGeom.comp_mulBy, EllipticCurveGeom.comp_mulBy, zpow_natCast,
      zpow_neg_one, hy]
  have hv' := congrArg (fun f ↦ f.left) hv
  change (d.left ≫ i.left) ≫ (T.mulBy (u.val.val : ℤ)).left =
    (d.left ≫ i.left) ≫ (T.mulBy (-1)).left at hv'
  rw [show d.left = toKernel E p hS n from rfl, toKernel_comp_inclusion E p hS n,
    T.mulBy_neg_one_left] at hv'
  exact (residualUnit_subschemeι E p hS n u).trans hv'

/-- The unit action on the primitive divisor as a scheme. -/
def residualSchemeUnits :
    (ZMod (p ^ (n + 1)))ˣ →* Aut (primitiveIdeal E p hS n).subscheme :=
  (Functor.mapAut (residualOver E p hS n) (Over.forget _)).comp (residualUnits E p hS n)

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) [CharP K p]

private abbrev U := universalFamily K N hN hlevel

variable [IsSchemeTheoreticallyDominant
    (fromGeneratorOpen (U hN hlevel).curve p (charFullLevel hN hlevel p) n)]

/-- The Igusa-unit action on the underlying primitive modular scheme. -/
def unitAction : (ZMod (p ^ (n + 1)))ˣ →* Aut (primitiveLevel hN hlevel p n) :=
  residualSchemeUnits (U hN hlevel).curve p (charFullLevel hN hlevel p) n

theorem unitAction_commute (u : (ZMod (p ^ (n + 1)))ˣ) (g : SL(2, ZMod N)ᵐᵒᵖ) :
    Commute (unitAction p n hN hlevel u) (primitiveSLAction hN hlevel p n g) := by
  apply Aut.ext
  apply Iso.ext
  exact primitiveProjection_residualUnit (U hN hlevel).curve p (charFullLevel hN hlevel p) n
    (familyPullback hN hlevel (Matrix.SpecialLinearGroup.toGL g.unop)) u

/-- The product of the tame basis action and the Igusa action on the primitive divisor. -/
def jointAction : (ZMod (p ^ (n + 1)))ˣ × SL(2, ZMod N)ᵐᵒᵖ →*
    Aut (primitiveLevel hN hlevel p n) :=
  MonoidHom.noncommCoprod (unitAction p n hN hlevel) (primitiveSLAction hN hlevel p n)
    (unitAction_commute p n hN hlevel)

/-- The pure tame sign agrees with the Igusa unit sign on every primitive level. -/
theorem primitiveSLAction_negOne_eq_unitAction :
    primitiveSLAction hN hlevel p n (MulOpposite.op (-1)) = unitAction p n hN hlevel (-1) := by
  apply Aut.ext
  apply Iso.ext
  let E := (U hN hlevel).curve
  let h := charFullLevel hN hlevel p
  let j := (primitiveIdeal E p h n).subschemeι
  change primitiveMap hN hlevel p (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))) n =
    (residualUnit E p h n (-1)).left
  apply (cancel_mono j).mp
  exact (primitiveMap_negOne_subschemeι hN hlevel p n).trans
    (residualUnit_negOne_subschemeι E p h n).symm

/-- The diagonal sign acts trivially on the primitive Igusa cover. -/
theorem jointAction_negOne :
    jointAction p n hN hlevel (-1, MulOpposite.op (-1)) = 1 := by
  change unitAction p n hN hlevel (-1) * primitiveSLAction hN hlevel p n (MulOpposite.op (-1)) = 1
  have h : (-1 : (ZMod (p ^ (n + 1)))ˣ) * -1 = 1 := Units.ext (by simp)
  rw [primitiveSLAction_negOne_eq_unitAction, ← map_mul, h, map_one]

omit [NeZero N] in
/-- The diagonal sign is a genuinely nonidentity element at tame level at least three. -/
theorem sl_negOne_ne_one (h : 3 ≤ N) : (-1 : SL(2, ZMod N)) ≠ 1 := by
  intro hneg
  have hz : (-1 : ZMod N) = 1 := Matrix.SpecialLinearGroup.neg_one_eq_one_iff.mp hneg
  have hv := val_negOne_add_one (show 0 < N by omega)
  let _ : Fact (1 < N) := ⟨by omega⟩
  rw [hz, ZMod.val_one] at hv
  omega

#print axioms sl_negOne_ne_one

#print axioms jointAction_negOne

#print axioms jointAction

end
end IgusaTameAction
