import IgusaArithmeticOrdinary
import IgusaArithmeticPadic
import IgusaArithmeticTame
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
import TauCeti.Data.Nat.Prime.Basic

/-! # The adelic arithmetic representation of a nonisotrivial elliptic curve -/

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped Classical MatrixGroups PadicInt WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

variable {F L : Type} [Field F] [Field L] [IsSepClosed L] [Algebra F L]
variable (E : WeierstrassCurve F) [E.IsElliptic]

/-- A rank-two basis of the actual prime-adic Tate module. -/
def tamePadicBasis (q : ℕ) [Fact q.Prime] (hq : (q : L) ≠ 0) :
    Module.Basis (Fin 2) ℤ_[q] (TateModule q (E⁄L).toAffine.Point) :=
  (Pi.basisFun ℤ_[q] (Fin 2)).map ((E⁄L).nonempty_linearEquiv_tateModule hq).some.symm

/-- The arithmetic prime-adic Galois representation in a chosen rank-two basis. -/
def tamePadicAction (q : ℕ) [Fact q.Prime] (hq : (q : L) ≠ 0) :
    (L ≃ₐ[F] L) →* GL (Fin 2) ℤ_[q] :=
  (tamePadicBasis E q hq).toGL.toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp
      (E.tateModuleGaloisRepresentation q).asGroupHom)

/-- The chosen matrix acts as the actual Tate-module Galois automorphism. -/
theorem tamePadicAction_apply (q : ℕ) [Fact q.Prime] (hq : (q : L) ≠ 0)
    (σ : L ≃ₐ[F] L) (x : TateModule q (E⁄L).toAffine.Point) :
    (tamePadicBasis E q hq).toGL.symm (tamePadicAction E q hq σ) x =
      E.tateModuleGaloisRepresentation q σ x := by
  change (tamePadicBasis E q hq).toGL.symm ((tamePadicBasis E q hq).toGL _) x = _
  rw [MulEquiv.symm_apply_apply]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP F p]

include F in
omit [IsSepClosed L] in
theorem cast_ne_zero_of_otherPrime (q : Nat.Primes) (hq : (q : ℕ) ≠ p) :
    (q.val : L) ≠ 0 := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  intro h
  have hd := (CharP.cast_eq_zero_iff L p q.val).mp h
  exact hq (((Nat.dvd_prime q.property).mp hd).resolve_left (Fact.out : p.Prime).ne_one).symm

/-- Take the actual wild and prime-to-p Tate-module representations together,
using rank-two bases for the tame factors. -/
def arithmeticAdelicAction {k : Type} [Field k] [Algebra k F] (hE : Transcendental k E.j) :
    (L ≃ₐ[F] L) →* (ℤ_[p]ˣ × (∀ q : {q : Nat.Primes // (q : ℕ) ≠ p}, GL (Fin 2) ℤ_[(q.val : ℕ)])) :=
  (ordinaryVerschiebungPadicAction E.toEllipticCurveGeom p
    (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F))
    (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE)).prod
    { toFun := fun σ q ↦ tamePadicAction E q.val.val (cast_ne_zero_of_otherPrime (F := F) (L := L) (p := p) q.val q.property) σ
      map_one' := funext fun _ ↦ map_one _
      map_mul' := fun σ τ ↦ funext fun _ ↦ map_mul _ σ τ }

#print axioms tamePadicAction_apply
#print axioms arithmeticAdelicAction

end
end IgusaArithmetic
