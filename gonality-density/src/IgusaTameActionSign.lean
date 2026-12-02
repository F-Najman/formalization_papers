import IgusaTameActionPrimitive
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-! # The tame sign on the universal elliptic family -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction IgusaOrdinaryScheme
open scoped MatrixGroups

namespace IgusaTameAction

noncomputable section

universe u

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]
variable (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev P := ModuliProblem.gamma (Spec (.of K)) N
private abbrev U := universalFamily K N hN hlevel

/-- Elliptic negation as an arrow of pointed families over the identity. -/
def familyNeg (E : EllObj (Spec (.of K))) : E ⟶ E where
  base := 𝟙 _
  base_structureMap := Category.id_comp _
  total := E.curve.neg
  isPullback := IsPullback.of_horiz_isIso ⟨by simp⟩
  zero_total := by simp

private theorem pointsPullback_familyNeg (E : EllObj (Spec (.of K)))
    (Q : 𝟙_ (Over E.base) ⟶ Over.mk E.curve.structureMap) :
    EllipticCurveGeom.pointsPullback (familyNeg E).isPullback (familyNeg E).zero_total Q = Q⁻¹ := by
  symm
  apply (EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
  change (Q⁻¹).left ≫ E.curve.neg = 𝟙 _ ≫ Q.left
  rw [← E.curve.mulBy_neg_one_left, ← Over.comp_left, E.curve.comp_mulBy, zpow_neg_one, inv_inv,
    Category.id_comp]

omit [NeZero N] in
private theorem zmodProd_negOne (x : Multiplicative (ZMod N × ZMod N)) :
    zmodProdMulAutEquiv N (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))) x = x⁻¹ := by
  let a := x.toAdd.1
  let b := x.toAdd.2
  change zmodProdMulAutEquiv N (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N)))
    (.ofAdd (a, b)) = .ofAdd (-a, -b)
  rw [zmodProdMulAutEquiv_apply, Matrix.SpecialLinearGroup.toGL_neg_one]
  congr 1
  ext <;> simp

private theorem changeMark_negOne_eq (E : EllObj (Spec (.of K))) (β : (P (K := K) (N := N)).obj (op E)) :
    changeMark (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))) β =
      (P (K := K) (N := N)).map (familyNeg E).op β := by
  apply (ModuliProblem.gammaEquiv E).injective
  apply Subtype.ext
  simp only [changeMark, ModuliProblem.gammaEquiv_gammaAction_hom_app, ModuliProblem.gammaEquiv_map]
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulOpposite.unop_op,
    zmodProd_negOne, map_inv, pointsPullback_familyNeg]

/-- Acting by the tame central matrix `-I` induces elliptic negation on the representing family. -/
theorem familyMap_negOne :
    familyMap hN hlevel (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))) =
      familyNeg (U hN hlevel) := by
  let g := Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))
  let β := universalMark K N hN hlevel
  have hm := (changeMark_negOne_eq (U hN hlevel) β).symm
  have hb : (familyNeg (U hN hlevel)).base = classifyFullLevel (changeMark g β) := by
    rw [← hm, classifyFullLevel_map, classify_universalMark]
    exact (Category.comp_id _).symm
  exact (existsUnique_universalFamily K N hN hlevel (changeMark g β)).unique
    ⟨familyMap_base hN hlevel g, familyMap_mark hN hlevel g⟩ ⟨hb, hm⟩

/-- The tame sign acts trivially on the base modular curve. -/
@[simp] theorem schemeIso_negOne :
    (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N)))).hom = 𝟙 _ :=
  congrArg EllObj.Hom.base (familyMap_negOne hN hlevel)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem twisted_proj_neg {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {a : S ⟶ S} (ha : a = 𝟙 S)
    (Q : FamilyPullback E E a) (hq : Q.proj = E.neg) (hS : (p : Γ(S, ⊤)) = 0) :
    (Q.twisted p hS).proj = (E.baseChange (S.frobenius p hS)).neg := by
  let t := S.frobenius p hS
  let R := FamilyPullback.canonical E t
  let e := E.baseChangeIso t
  apply R.cartesian.hom_ext
  · have hc : (Q.twisted p hS).proj ≫ R.proj = R.proj ≫ Q.proj := by
      let m := pullback.map E.structureMap t E.structureMap t Q.proj a a
        Q.cartesian.w.symm (Scheme.frobenius_naturality _ hS a)
      change (e.hom ≫ m ≫ e.inv) ≫ e.hom ≫ pullback.fst _ _ =
        (e.hom ≫ pullback.fst _ _) ≫ Q.proj
      simp [m, pullback.map, Category.assoc]
    rw [hc, hq]
    simpa only [EllipticCurveGeom.mulBy_neg_one_left] using
      (EllipticCurveGeom.mulBy_left_comp_of_isPullback R.cartesian R.zero (-1)).symm
  · have hc := (Q.twisted p hS).cartesian.w
    exact hc.trans ((congrArg ((E.baseChange t).structureMap ≫ ·) ha).trans
      ((Category.comp_id _).trans (EllipticCurveGeom.neg_structureMap _).symm))

private theorem tower_proj_neg {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {a : S ⟶ S} (ha : a = 𝟙 S)
    (Q : FamilyPullback E E a) (hq : Q.proj = E.neg) (hS : (p : Γ(S, ⊤)) = 0) (r : ℕ) :
    (Q.tower p hS r).proj = (twist E p hS r).neg := by
  induction r with
  | zero => exact hq
  | succ r ih => exact twisted_proj_neg p ha _ ih hS

/-- A pointed family comparison given by negation lifts as negation on the containing twist. -/
theorem primitiveProjection_neg {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {a : S ⟶ S} (ha : a = 𝟙 S)
    (Q : FamilyPullback E E a) (hq : Q.proj = E.neg) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    primitiveProjection Q p hS n ≫ (primitiveIdeal E p hS n).subschemeι =
      (primitiveIdeal E p hS n).subschemeι ≫ (twist E p hS (n + 1)).neg := by
  exact (primitiveProjection_ι Q p hS n).trans
    (congrArg ((primitiveIdeal E p hS n).subschemeι ≫ ·) (tower_proj_neg p ha Q hq hS (n + 1)))

/-- The tame sign on every Igusa divisor is induced by negation on its elliptic twist. -/
@[reassoc] theorem primitiveMap_negOne_subschemeι (n : ℕ) :
    let E := (U hN hlevel).curve
    let h := charFullLevel hN hlevel p
    let j := (primitiveIdeal E p h n).subschemeι
    primitiveMap hN hlevel p (Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))) n ≫ j =
      j ≫ (twist E p h (n + 1)).neg := by
  let g := Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ZMod N))
  exact primitiveProjection_neg p (schemeIso_negOne hN hlevel) (familyPullback hN hlevel g)
    (congrArg EllObj.Hom.total (familyMap_negOne hN hlevel)) (charFullLevel hN hlevel p) n

#print axioms primitiveMap_negOne_subschemeι

#print axioms schemeIso_negOne

end
end IgusaTameAction
