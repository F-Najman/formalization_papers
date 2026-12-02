import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic

/-!
# Splitting the geometric Tate level cover over a field

After adjoining the roots of unity and a root of the Tate period, all points of the
given order on the Tate elliptic curve descend from any further complete extension.
-/

open TauCeti Function WeierstrassCurve WeierstrassCurve.Affine
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj TauCeti.AlgebraicGeometry
open scoped AddSubgroup

namespace NajmanSupersingular.YOneModel

noncomputable section

variable {K L M : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField L] [NormedAlgebra K L] [CompleteSpace L] [IsUltrametricDist L] [DecidableEq L]
  [NormedField M] [NormedAlgebra K M] [CompleteSpace M] [IsUltrametricDist M] [DecidableEq M]

/-- Tate `n`-torsion is already rational over the field containing a primitive root of unity
and an `n`th root of the period. The target can be any further complete normed extension. -/
theorem tateTorsion_surjective_of_periodRoot (inc : L →ₐ[K] M) (hinc : Continuous inc)
    (q : Kˣ) (hq : ‖(q : K)‖ < 1) (n : ℕ) [NeZero n] {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (u : Lˣ) (hu : u ^ n = Units.map (algebraMap K L : K →* L) q) :
    Surjective (torsionByMap (n : ℤ) (Point.map (W' := (tateCurveAt q hq).toAffine) inc).toIntLinearMap) := by
  let uM := Units.map (inc : L →* M) u
  have huM : uM ^ n = Units.map (algebraMap K M : K →* M) q := by
    apply Units.ext
    simpa [uM, ← map_pow] using congrArg (fun v : Lˣ ↦ inc (v : L)) hu
  intro P
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (tateTorsionExponent M q hq n P)
  obtain ⟨ηM, hP⟩ := exists_tateRootsOfUnityHom_add_zsmul_tateDivisionPoint M q hq n uM huM P a ha.symm
  have hpr : (primitiveRoots n L).Nonempty := ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩
  let ηL := (rootsOfUnityEquivOfPrimitiveRoots (f := inc) inc.injective hpr).symm ηM.toMul
  have hη : restrictRootsOfUnity inc n ηL = ηM.toMul := by
    apply Subtype.ext
    apply Units.ext
    simpa only [restrictRootsOfUnity_coe_apply, Units.coe_map] using
      rootsOfUnityEquivOfPrimitiveRoots_symm_apply (f := inc) inc.injective hpr ηM.toMul
  have hd : torsionByMap (n : ℤ) (Point.map inc).toIntLinearMap
      (tateDivisionPoint q hq n u hu) = tateDivisionPoint q hq n uM huM := by
    apply Subtype.ext
    simpa only [coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap, coe_tateDivisionPoint,
      uM] using map_tateUnitHom q hq inc hinc u
  refine ⟨tateRootsOfUnityHom L q hq n (.ofMul ηL) + a • tateDivisionPoint q hq n u hu, ?_⟩
  rw [map_add, map_zsmul, torsionByMap_tateRootsOfUnityHom q hq n inc hinc, hη, hd]
  exact hP.symm

/-- Every exact-order geometric marking of the Tate curve descends to an exact-order marking
over the field with the Kummer period root. The descended marked curve is classified by the
actual fine `Y₁(n)` scheme, with its prescribed universal marked curve. -/
theorem exists_yOne_of_tate_exactOrder_over_periodRoot (inc : L →ₐ[K] M) (hinc : Continuous inc)
    (q : Kˣ) (hq : ‖(q : K)‖ < 1) (n : ℕ) (hn : 4 ≤ n) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (u : Lˣ) (hu : u ^ n = Units.map (algebraMap K L : K →* L) q)
    (P : ((tateCurveAt q hq)⁄M).toAffine.Point) (hP : addOrderOf P = n) :
    let W := (tateCurveAt q hq)⁄L
    ∃ Q : W.toAffine.Point, Point.map (W' := (tateCurveAt q hq).toAffine) inc Q = P ∧ addOrderOf Q = n ∧
      let E := W.toEllipticCurveGeom
      let Q' := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q)
      ∃ (f : Spec (.of L) ⟶ UniversalTate.yOne n)
        (g : E.carrier ⟶ UniversalTate.curveGeom.carrier),
        IsPullback g E.structureMap UniversalTate.curveGeom.structureMap (f ≫ UniversalTate.yOneι n) ∧
        E.zero ≫ g = f ≫ UniversalTate.yOneι n ≫ UniversalTate.curveGeom.zero ∧
        Q'.left ≫ g = f ≫ UniversalTate.yOneι n ≫ UniversalTate.pointHom.left := by
  have : NeZero n := ⟨by omega⟩
  let fLM := Point.map (W' := (tateCurveAt q hq).toAffine) inc
  have hk : P ∈ AddSubgroup.torsionBy _ ((n : ℕ) : ℤ) :=
    AddSubgroup.torsionBy.nsmul_iff.mpr (hP ▸ addOrderOf_nsmul_eq_zero P)
  obtain ⟨Q, hQ⟩ := tateTorsion_surjective_of_periodRoot inc hinc q hq n hζ u hu ⟨P, hk⟩
  have hQP : fLM Q.val = P := congrArg Subtype.val hQ
  have horder : addOrderOf Q.val = n := by
    rw [← addOrderOf_injective fLM (Point.map_injective inc), hQP, hP]
  refine ⟨Q.val, hQP, horder, ?_⟩
  let W := (tateCurveAt q hq)⁄L
  let E := W.toEllipticCurveGeom
  let Q' := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q.val)
  have horder' : orderOf Q' = n := (W.toEllipticCurveGeomPointsMulEquiv.symm.orderOf_eq _).trans horder
  have hnaive := (EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq (E := E) (P := Q')).mpr horder'
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hnaive
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff] at hnaive
  obtain ⟨⟨f, g⟩, ⟨hcart, hzero, hmark⟩, _⟩ := EllipticCurveGeom.existsUnique_yOne hn hnaive.1 hnaive.2
  exact ⟨f, g, hcart, by simpa only [Category.assoc] using hzero,
    by simpa only [Category.assoc] using hmark⟩

#print axioms tateTorsion_surjective_of_periodRoot
#print axioms exists_yOne_of_tate_exactOrder_over_periodRoot

end
end NajmanSupersingular.YOneModel
