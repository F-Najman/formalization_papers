import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
import TauCeti.RingTheory.RootsOfUnity.ZMod
import Mathlib.Data.ZMod.QuotientRing

/-! # The unipotent action on the affine Tate torsion marking -/

open TauCeti WeierstrassCurve WeierstrassCurve.Affine
open Additive
open scoped AddSubgroup

namespace IgusaTameCuspInertia

noncomputable section

variable {F L : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [NormedField L] [NormedAlgebra F L] [CompleteSpace L] [IsUltrametricDist L] [DecidableEq L]
  (q : Fˣ) (hq : ‖(q : F)‖ < 1) (N : ℕ) [NeZero N] {ζ : Lˣ}
  (hζ : IsPrimitiveRoot ζ N) (u : Lˣ) (hu : u ^ N = Units.map (algebraMap F L : F →* L) q)

private abbrev TatePoint := ((tateCurveAt q hq)⁄L).toAffine.Point
private abbrev Torsion := Submodule.torsionBy ℤ (TatePoint (L := L) q hq) (N : ℤ)
private abbrev Q := tateDivisionPoint q hq N u hu

private def rootHom : ZMod N →+ Torsion (L := L) q hq N :=
  (tateRootsOfUnityHom L q hq N).comp hζ.zmodEquivRootsOfUnity.toAddMonoidHom

private def divisionHom : ZMod N →+ Torsion (L := L) q hq N :=
  ZMod.lift N ⟨zmultiplesHom _ (Q q hq N u hu), by
    change (↑N : ℤ) • Q q hq N u hu = 0
    apply Subtype.ext
    exact (Q q hq N u hu).property⟩

omit [NeZero N] in
private theorem divisionHom_intCast (a : ℤ) :
    divisionHom q hq N u hu (a : ZMod N) = a • Q q hq N u hu := by
  rw [divisionHom, ZMod.lift_coe, zmultiplesHom_apply]

private def exponentEquiv (n : ℕ) : QuotSMulTop (n : ℤ) ℤ ≃+ ZMod n :=
  ((Submodule.quotEquivOfEq _ _ (by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])).toAddEquiv.trans
      (Int.quotientSpanEquivZMod (n : ℤ)).toAddEquiv)

private theorem exponentEquiv_intCast (n : ℕ) (a : ℤ) :
    exponentEquiv n (a : QuotSMulTop (n : ℤ) ℤ) = (a : ZMod n) := by
  change Int.quotientSpanEquivZMod (↑n : ℤ) (Ideal.Quotient.mk _ a) = (a : ZMod n)
  exact RingHom.congr_fun (Int.quotientSpanEquivZMod_comp_Quotient_mk (n : ℤ)) a

private theorem rootHom_one :
    rootHom q hq N hζ 1 = tateRootsOfUnityHom L q hq N (.ofMul ⟨ζ, (mem_rootsOfUnity _ _).mpr hζ.pow_eq_one⟩) := by
  apply congrArg (tateRootsOfUnityHom L q hq N)
  apply Additive.toMul.injective
  apply Subtype.ext
  change (↑((hζ.zmodEquivRootsOfUnity (1 : ZMod N)).toMul) : Lˣ) = ζ
  simpa only [Nat.cast_one, pow_one] using hζ.coe_zmodEquivRootsOfUnity_apply_natCast 1

/-- The basis defined by the primitive root of unity and the chosen root of the Tate period. -/
def tateAffineMark : ZMod N × ZMod N →+ TatePoint (L := L) q hq :=
  (Torsion (L := L) q hq N).subtype.toAddMonoidHom.comp
    ((rootHom q hq N hζ).coprod (divisionHom q hq N u hu))

/-- The first basis vector is the point of the primitive root of unity. -/
theorem tateAffineMark_first :
    tateAffineMark q hq N hζ u hu (1, 0) = tateUnitHom L q hq (.ofMul ζ) := by
  change (↑(rootHom q hq N hζ 1 + divisionHom q hq N u hu 0) :
    TatePoint (L := L) q hq) = _
  rw [map_zero, add_zero, rootHom_one]
  rfl

/-- The second basis vector is the point of the root of the Tate period. -/
theorem tateAffineMark_second :
    tateAffineMark q hq N hζ u hu (0, 1) = tateUnitHom L q hq (.ofMul u) := by
  change (↑(rootHom q hq N hζ 0 + divisionHom q hq N u hu 1) :
    TatePoint (L := L) q hq) = _
  rw [map_zero, zero_add, ← Int.cast_one, divisionHom_intCast, one_zsmul]
  rfl

theorem tateAffineMark_injective : Function.Injective (tateAffineMark q hq N hζ u hu) := by
  have hexp (a b : ZMod N) :
      exponentEquiv N (tateTorsionExponent L q hq N
        (rootHom q hq N hζ a + divisionHom q hq N u hu b)) = b := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective b
    rw [map_add, rootHom, AddMonoidHom.comp_apply, tateTorsionExponent_tateRootsOfUnityHom, zero_add,
      divisionHom_intCast, map_zsmul, tateTorsionExponent_tateDivisionPoint, zsmul_one,
      exponentEquiv_intCast]
  have hi : Function.Injective (rootHom q hq N hζ) :=
    (tateRootsOfUnityHom_injective L q hq N (NeZero.ne N)).comp hζ.zmodEquivRootsOfUnity.injective
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  have he' : rootHom q hq N hζ a + divisionHom q hq N u hu b =
      rootHom q hq N hζ c + divisionHom q hq N u hu d := Subtype.ext he
  have hr := congrArg (fun P ↦ exponentEquiv N (tateTorsionExponent L q hq N P)) he'
  rw [hexp, hexp] at hr
  subst d
  exact Prod.ext (hi (add_right_cancel he')) rfl

/-- The Kummer generator fixes the root-of-unity vector and adds it to the division vector. -/
theorem tateAffineMark_map (σ : L →ₐ[F] L) (hσ : Continuous σ) (hfix : σ (ζ : L) = ζ)
    (huσ : Units.map (σ : L →* L) u = ζ * u) (a b : ZMod N) :
    Point.map σ (tateAffineMark q hq N hζ u hu (a, b)) =
      tateAffineMark q hq N hζ u hu (a + b, b) := by
  let f := Point.map (W' := (tateCurveAt q hq).toAffine) σ
  have hP : f (tateUnitHom L q hq (.ofMul ζ)) = tateUnitHom L q hq (.ofMul ζ) := by
    have hη : Units.map (σ : L →* L) ζ = ζ := Units.ext hfix
    dsimp only [f]
    rw [map_tateUnitHom q hq σ hσ, hη]
  have hQ : f (tateUnitHom L q hq (.ofMul u)) =
      tateUnitHom L q hq (.ofMul ζ) + tateUnitHom L q hq (.ofMul u) := by
    dsimp only [f]
    rw [map_tateUnitHom q hq σ hσ, huσ, ofMul_mul, map_add]
  let φ := tateAffineMark q hq N hζ u hu
  have split (a b : ℤ) :
      φ ((a : ZMod N), (b : ZMod N)) =
        a • φ (1, 0) + b • φ (0, 1) := by
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    ext <;> simp [zsmul_eq_mul]
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
  change f (φ ((i : ZMod N), (j : ZMod N))) = φ ((i : ZMod N) + (j : ZMod N), (j : ZMod N))
  rw [← Int.cast_add, split, split, map_add, map_zsmul, map_zsmul]
  change i • f (tateAffineMark q hq N hζ u hu (1, 0)) +
      j • f (tateAffineMark q hq N hζ u hu (0, 1)) =
    (i + j) • tateAffineMark q hq N hζ u hu (1, 0) +
      j • tateAffineMark q hq N hζ u hu (0, 1)
  rw [tateAffineMark_first, tateAffineMark_second, hP, hQ, add_zsmul, smul_add, add_assoc]

#print axioms tateAffineMark_first
#print axioms tateAffineMark_injective
#print axioms tateAffineMark_map

end

end IgusaTameCuspInertia
