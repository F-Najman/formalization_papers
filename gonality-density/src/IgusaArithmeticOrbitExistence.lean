import IgusaArithmeticJointModuli
import IgusaArithmeticMarkedPoint
import IgusaArithmeticLevel

/-! # Actual marking orbits on the chosen fine components -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IgusaPrincipalMass IgusaMarkedTower
open IgusaTameCuspInertia IgusaGenericOrientation IgusaTameAction
open IgusaAuxiliaryOrdinary IgusaAuxiliaryCurve IgusaAuxiliaryModuli
open IgusaOrdinaryScheme IgusaAllTame IgusaGonality
open scoped MatrixGroups WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

attribute [local instance] Classical.decEq

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
variable {p N : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
variable (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j)

private abbrev hcharF := Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)
private abbrev hcharK := Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of k)
private abbrev b := Spec.map (CommRingCat.ofHom (algebraMap k F))
private abbrev specBase := Spec.map (CommRingCat.ofHom (algebraMap k L))
private abbrev hOrd := isGeometricallyOrdinary_of_transcendental_j (p := p) E hE

private abbrev BType (M : ℕ) :=
  Module.Basis (Fin 2) (ZMod M) (AddSubgroup.torsionBy (E⁄L).toAffine.Point (M : ℤ))

/-- The arithmetic finite action in a specified basis, oriented as the
fine moduli chart orients change of generator. -/
def arithmeticOrientedLevelAction {M : ℕ} [NeZero M] (B : BType (L := L) E M)
    (hM : (M : L) ≠ 0) (e : ℕ) : (L ≃ₐ[F] L) →* LevelGroup p e M :=
  ((invMonoidHom (α := (ZMod (p ^ e))ˣ)).comp
    (ordinaryVerschiebungAction E.toEllipticCurveGeom p hcharF e (hOrd E hE))).prod
      (geometricTameAction (k := k) E M B hM)

private local instance presentationNeZero : NeZero (presentationLevel p N) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

variable (hN : 0 < N) (ht : ¬ p ∣ N)

local notation "D" => presentationLevel p N
local notation "T" => presentationMark k p N hN ht
local notation "X" => extensionModel (L := L) E (b (k := k))
local notation "Y" => fieldModel E (b (k := k))

/-- A chosen presentation of fine level at least four has an actual marking of
the given elliptic curve in every wild degree. Its orbit is the arithmetic
finite action in the basis that realizes this component. -/
theorem exists_arithmeticPresentationOrbit (h4 : 4 ≤ D) (e : ℕ) :
    ∃ (B : BType (L := L) E D) (a : Spec (.of L) ⟶ affineChart T e),
      a ≫ (affineChart T e ↘ Spec (.of k)) = specBase (k := k) ∧
      Transcendental k
        ((Scheme.ΓSpecIso (.of L)).hom (a.appTop (chartJSection hN ht e))) ∧
      ∀ σ : L ≃ₐ[F] L,
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a ≫
          (chartAction T e ((arithmeticOrientedLevelAction (p := p) E hE B
            (by simpa only [map_natCast] using (map_ne_zero (algebraMap k L)).mpr (T).tame) e σ)⁻¹)).asIso.hom := by
  let c := b (k := k) (F := F)
  obtain ⟨α, hα⟩ := exists_arithmeticTameMark (L := L) E T h4
  let f := arithmeticClassifyingFamily E T α hα
  have hf := arithmeticClassifyingFamily_mark E T α hα
  have hD : (D : L) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k L)).mpr (T).tame
  let B := fullLevelEquivBasis (E⁄L) D hD (coordinateMark E c α)
  let t := arithmeticTamePoint E T α hα
  have htOver : t ≫ (T).baseMap = specBase (k := k) :=
    arithmeticTamePoint_over E T α hα
  have hbase : f.base ≫ (T).baseMap = specBase (k := k) := htOver
  have hj :
      (Scheme.ΓSpecIso (.of L)).hom (f.base.appTop (markedFamily T).curve.j) =
        algebraMap F L E.j := by
    rw [EllipticCurveGeom.appTop_j_of_isPullback f.isPullback f.zero_total,
      WeierstrassCurve.j_toEllipticCurveGeom, Iso.inv_hom_id_apply]
    exact E.map_j (algebraMap F L)
  have htrans : Transcendental k (algebraMap F L E.j) :=
    (transcendental_algebraMap_iff (algebraMap F L).injective).mpr hE
  cases e with
  | zero =>
    refine ⟨B, t, htOver, ?_, ?_⟩
    · change Transcendental k ((Scheme.ΓSpecIso (.of L)).hom (t.appTop (markedFamily T).curve.j))
      exact hj.symm ▸ htrans
    · intro σ
      let r := geometricTameAction (k := k) E D B hD σ
      have hh := tameFinePoint_galoisOrbit E c hD T α t
        (arithmeticTamePoint_inclusion E T α hα) σ
      change autBase σ.toAlgHom ≫ t = t ≫ componentMap (T).tame (T).fine (T).point
        (Theorem12.tameComponent_stable T) (r⁻¹)⁻¹
      rwa [inv_inv]
  | succ n =>
    let hY := ellipticChar p hcharK Y
    have hOrdF : IsGeometricallyOrdinary E.toEllipticCurveGeom p := hOrd E hE
    have hOrdL : IsGeometricallyOrdinary (E⁄L).toEllipticCurveGeom p := by
      let : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
      apply isGeometricallyOrdinary_of_transcendental_j (k := k) (p := p)
      change Transcendental k (E.map (algebraMap F L)).j
      rwa [E.map_j]
    obtain ⟨z⟩ := nonempty_arithmeticGeneratorPoints (L := L)
      (Y).curve p hY hOrdF n
    let a := arithmeticPositivePoint E c T n z f
    have ha := arithmeticPositivePoint_projection E c T n z f
    refine ⟨B, a, ?_, ?_, ?_⟩
    · change a ≫ (T).projection n ≫ (T).baseMap = _
      rw [← Category.assoc, show a ≫ (T).projection n = _ from ha, hbase]
    · change Transcendental k ((Scheme.ΓSpecIso (.of L)).hom
        (a.appTop (((T).projection n).appTop (markedFamily T).curve.j)))
      rw [← CommRingCat.comp_apply ((T).projection n).appTop a.appTop, ← Scheme.Hom.comp_appTop,
        show a ≫ (T).projection n = _ from ha]
      change Transcendental k ((Scheme.ΓSpecIso (.of L)).hom
        (f.base.appTop (markedFamily T).curve.j))
      rwa [hj]
    · intro σ
      exact arithmeticPositivePoint_galoisOrbit E c T n z f α hf hD hOrdF hOrdL σ

#print axioms arithmeticOrientedLevelAction
#print axioms exists_arithmeticPresentationOrbit

end
end IgusaArithmetic
