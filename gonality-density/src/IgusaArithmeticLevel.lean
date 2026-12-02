import IgusaArithmeticOrdinary
import IgusaArithmeticQuotient
import IgusaArithmeticTame
import IgusaArithmeticWild

/-! # The finite arithmetic level action and the index bound from a marking orbit -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaAllTame IgusaAuxiliaryCurve IgusaGonality IgusaOrdinaryScheme
open scoped MatrixGroups WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [DecidableEq L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
variable {p N : ℕ} [Fact p.Prime] [CharP F p] [NeZero N]
variable (E : WeierstrassCurve F) [E.IsElliptic] (hNL : (N : L) ≠ 0)
variable (b : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ)))

/-- The arithmetic elliptic Galois action at a finite level, with its wild factor
from the actual iterated Verschiebung kernel and tame factor from elliptic torsion. -/
def geometricLevelAction (e : ℕ) (hOrd : IsGeometricallyOrdinary E.toEllipticCurveGeom p) :
    (L ≃ₐ[F] L) →* LevelGroup p e N :=
  (ordinaryVerschiebungAction E.toEllipticCurveGeom p
    (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)) e hOrd).prod
      (geometricTameAction (k := k) E N b hNL)

section Bound

variable [CharP k p] [IsGalois F L] (hN : 0 < N) (ht : ¬ p ∣ N)
    (hNM : N ∣ presentationLevel p N)

private local instance presentationNeZero : NeZero (presentationLevel p N) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

local notation "T" => presentationMark k p N hN ht
local notation "S" => Spec (CommRingCat.of L)
local notation "over" => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable (hE : Transcendental k E.j)
private abbrev nonconstantAction (e : ℕ) :=
  geometricLevelAction (L := L) (k := k) E hNL b e
    (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE)

local notation "ρE" => nonconstantAction E hNL b hE

/-- The arithmetic finite-level index bound from a fine marked point and its
Galois orbit. The nonconstant j-hypothesis is on the given Weierstrass equation. -/
theorem geometricLevelAction_index_bound (e : ℕ) (hF : IsFunctionField k F) {d : ℕ}
    (hd : gonality k F ≤ d) (a : S ⟶ affineChart T e)
    (ha : a ≫ (affineChart T e ↘ Spec (.of k)) = over)
    (f : EllObj.mk S over (E⁄L).toEllipticCurveGeom ⟶ IgusaAuxiliaryOrdinary.markedFamily T)
    (hf : f.base = a ≫ chartTameProjection hN ht e)
    (horbit : ∀ σ : L ≃ₐ[F] L, ∃ g : LevelGroup p e (presentationLevel p N),
      tameReduction p e hNM g ∈ (ρE e).range ∧
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a ≫ (chartAction T e g).asIso.hom) :
    (ρE e).range.index ≤
      (24 * (p^2 + 1) * d) / (p - 1) := by
  let ρ := ρE e
  have hj : Transcendental k
      ((Scheme.ΓSpecIso (.of L)).hom (a.appTop (chartJSection hN ht e))) := by
    rw [chartJ_eval_of_elliptic_family hN ht e a E f hf]
    exact (transcendental_algebraMap_iff (algebraMap F L).injective).mpr hE
  exact IgusaPoonen.image_index_bound hN ht ρ hF hd
    (modularQuotientFieldDescendOfNonconstantJ hN ht hNM e ρ a ha hj horbit)

end Bound

#print axioms geometricLevelAction
#print axioms geometricLevelAction_index_bound

end
end IgusaArithmetic
