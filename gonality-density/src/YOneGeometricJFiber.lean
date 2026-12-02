import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints

/-!
# Geometric j-fibers on the fine modular curve

Over an algebraically closed field, the marked elliptic curves with fixed j-invariant
and a point of exact order `N` inject into the `N`-torsion of one elliptic curve.
-/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

universe u

variable {F : Type u} [Field F] [DecidableEq F] {N : ℕ}

/-- The j-invariant of a Tate normal-form pair of level `N`. -/
noncomputable def tateNormalFormJ (p : PointedWeierstrassCurve.tateNormalFormExactOrder F N) : F :=
  letI : (WeierstrassCurve.tateNormalForm p.val.1 p.val.2).IsElliptic :=
    ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.property⟩
  (WeierstrassCurve.tateNormalForm p.val.1 p.val.2).j

theorem finite_tateNormalFormJ_fiber [IsAlgClosed F] [NeZero N] (j : F) :
    Finite {p : PointedWeierstrassCurve.tateNormalFormExactOrder F N // tateNormalFormJ p = j} := by
  classical
  let A := {p : PointedWeierstrassCurve.tateNormalFormExactOrder F N // tateNormalFormJ p = j}
  by_cases h : Nonempty A
  · let p₀ := Classical.choice h
    let W (p : A) := WeierstrassCurve.tateNormalForm p.val.val.1 p.val.val.2
    let (p : A) : (W p).IsElliptic :=
      ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.val.property⟩
    let hb (p : A) : p.val.val.2 ≠ 0 :=
      (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp p.val.property).choose
    let P (p : A) := PointedWeierstrassCurve.tateNormalForm p.val.val.1 (hb p)
    have horder (p : A) : addOrderOf (P p).point = N :=
      ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp
        (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp p.val.property).choose_spec).2
    have hC (p : A) : ∃ C : WeierstrassCurve.VariableChange F, C • W p = W p₀ :=
      WeierstrassCurve.exists_variableChange_of_j_eq (W p) (W p₀)
        (p.property.trans p₀.property.symm)
    let T := {Q : PointedWeierstrassCurve F // Q.curve = W p₀ ∧ N • Q.point = 0}
    have : Finite (AddSubgroup.torsionBy (W p₀).toAffine.Point (N : ℤ)) :=
      (W p₀).finite_torsionBy (Int.natCast_ne_zero.mpr (NeZero.ne N))
    have : Finite T := by
      let toT : AddSubgroup.torsionBy (W p₀).toAffine.Point (N : ℤ) → T := fun Q ↦
        ⟨⟨W p₀, Q.val⟩, rfl, AddSubgroup.torsionBy.nsmul_iff.mp Q.property⟩
      refine Finite.of_surjective toT ?_
      rintro ⟨⟨E, Q⟩, hE, hQ⟩
      change E = W p₀ at hE
      subst E
      exact ⟨⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩, rfl⟩
    let toT : A → T := fun p ↦ ⟨(hC p).choose • P p, (hC p).choose_spec, by
      rw [PointedWeierstrassCurve.nsmul_smul_point_eq_zero_iff, ← horder p]
      exact addOrderOf_nsmul_eq_zero _⟩
    refine Finite.of_injective toT fun p q hpq ↦ Subtype.ext (Subtype.ext ?_)
    have he := congrArg (fun Q : T ↦ Q.val.tateNormalFormCoeffs) hpq
    simpa only [toT, P, PointedWeierstrassCurve.tateNormalFormCoeffs_smul,
      PointedWeierstrassCurve.tateNormalFormCoeffs_tateNormalForm, Prod.mk.eta] using he
  · have : IsEmpty A := not_nonempty_iff.mp h
    infer_instance

/-- The field-valued j-invariant of the actual fine modular scheme, evaluated in Tate normal form. -/
noncomputable def geometricYOneJ [NeZero N] (f : Spec (.of F) ⟶ UniversalTate.yOne.{u} N) : F :=
  tateNormalFormJ (UniversalTate.yOnePointsEquiv F N f)

/-- For a fixed geometric j-invariant there are finitely many level-`N` field-valued points. -/
theorem finite_geometricYOneJ_fiber [IsAlgClosed F] [NeZero N] (j : F) :
    Finite {f : Spec (.of F) ⟶ UniversalTate.yOne.{u} N // geometricYOneJ f = j} := by
  have := finite_tateNormalFormJ_fiber (N := N) j
  let toTate (f : {f : Spec (.of F) ⟶ UniversalTate.yOne.{u} N // geometricYOneJ f = j}) :
      {p : PointedWeierstrassCurve.tateNormalFormExactOrder F N // tateNormalFormJ p = j} :=
    ⟨UniversalTate.yOnePointsEquiv F N f.val, f.property⟩
  exact Finite.of_injective toTate fun f g hfg ↦
    Subtype.ext ((UniversalTate.yOnePointsEquiv F N).injective (congrArg Subtype.val hfg))

#print axioms finite_tateNormalFormJ_fiber
#print axioms finite_geometricYOneJ_fiber

end NajmanSupersingular.YOneModel
