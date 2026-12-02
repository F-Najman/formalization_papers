import IgusaTameActionPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant

/-! # The finite arithmetic representation on tame elliptic torsion -/

open TauCeti IgusaPrincipalMass IgusaTameAction WeierstrassCurve
open AlgebraicGeometry CategoryTheory Opposite ModuliProblem NajmanSupersingular
open scoped MatrixGroups WeierstrassCurve

namespace IgusaArithmetic
noncomputable section

variable {F L : Type} [Field F] [Field L] [DecidableEq L] [Algebra F L]
    (E : WeierstrassCurve F) (N : ℕ)

private abbrev TameTorsion := AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ)

/-- The Galois action on the points killed by N as a linear action over ZMod N. -/
def tameLinearAction : (L ≃ₐ[F] L) →*
    (TameTorsion (L := L) E N ≃ₗ[ZMod N] TameTorsion (L := L) E N) where
  toFun σ :=
    { Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) σ) with
      map_smul' := ZMod.map_smul
        (Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) σ)).toAddMonoidHom }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) (1 : L ≃ₐ[F] L)) x = x
    rw [map_one]
    rfl
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro x
    change Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) (σ * τ)) x =
      Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) σ)
        (Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) τ) x)
    rw [map_mul]
    rfl

theorem tameLinearAction_apply (σ : L ≃ₐ[F] L) (x : TameTorsion (L := L) E N) :
    tameLinearAction E N σ x = Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) σ) x :=
  rfl

variable (b : Module.Basis (Fin 2) (ZMod N) (TameTorsion (L := L) E N))

/-- The arithmetic mod-N representation in the chosen torsion basis. -/
def tameGLAction : (L ≃ₐ[F] L) →* GL (Fin 2) (ZMod N) :=
  b.toGL.toMonoidHom.comp (tameLinearAction E N)

variable [E.IsElliptic] [IsSepClosed L] [NeZero N] (hN : (N : L) ≠ 0)

include hN in
private theorem det_tameGLAction
    (hfix : ∀ (σ : L ≃ₐ[F] L) (z : rootsOfUnity N L), restrictRootsOfUnity σ N z = z)
    (σ : L ≃ₐ[F] L) :
    Matrix.GeneralLinearGroup.det (tameGLAction E N b σ) = 1 := by
  apply Units.ext
  have hd : LinearMap.det (tameLinearAction E N σ).toLinearMap = 1 := by
    apply Isogeny.det_eq_of_weilPairing_eq_smul hN
    intro x y
    change Isogeny.weilPairing (E⁄L) N hN (tameLinearAction E N σ x)
        (tameLinearAction E N σ y) = _
    rw [tameLinearAction_apply, tameLinearAction_apply, weilPairing_torsionGaloisAction, hfix]
    simp
  change Matrix.det ((b.toGL (tameLinearAction E N σ)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1
  rwa [Module.Basis.coe_toGL, LinearMap.det_toMatrix]

/-- Over a field fixing the roots of unity of order dividing N, the arithmetic
tame representation takes values in the determinant-one group. -/
def tameSLAction
    (hfix : ∀ (σ : L ≃ₐ[F] L) (z : rootsOfUnity N L), restrictRootsOfUnity σ N z = z) :
    (L ≃ₐ[F] L) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    ((tameGLAction E N b).codRestrict Matrix.GeneralLinearGroup.det.ker
      (fun σ ↦ MonoidHom.mem_ker.mpr (det_tameGLAction E N b hN hfix σ)))

@[simp] theorem toGL_tameSLAction
    (hfix : ∀ (σ : L ≃ₐ[F] L) (z : rootsOfUnity N L), restrictRootsOfUnity σ N z = z)
    (σ : L ≃ₐ[F] L) :
    Matrix.SpecialLinearGroup.toGL (tameSLAction E N b hN hfix σ) = tameGLAction E N b σ :=
  congrArg Subtype.val
    (Matrix.SpecialLinearGroup.toGLKerEquiv.apply_symm_apply
      (((tameGLAction E N b).codRestrict Matrix.GeneralLinearGroup.det.ker
        (fun τ ↦ MonoidHom.mem_ker.mpr (det_tameGLAction E N b hN hfix τ))) σ))

section Constants

open scoped IntermediateField

variable {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k F] [Algebra k L] [IsScalarTower k F L]

include k in
omit [DecidableEq L] [IsSepClosed L] in
/-- Every arithmetic Galois automorphism fixes the roots of unity already in
the algebraically closed constant field. -/
theorem restrictRootsOfUnity_eq_of_algClosedConstants
    (σ : L ≃ₐ[F] L) (z : rootsOfUnity N L) :
    restrictRootsOfUnity σ N z = z := by
  let x : L := (z.val : L)
  have hx : IsIntegral k x := by
    refine ⟨Polynomial.X ^ N - 1, ?_, ?_⟩
    · simpa only [Polynomial.C_1] using
        Polynomial.monic_X_pow_sub_C (1 : k) (NeZero.ne N)
    · have hroot : x ^ N = 1 := (mem_rootsOfUnity' N z.val).mp z.property
      simp [hroot]
  let : Algebra.IsAlgebraic k k⟮x⟯ := IntermediateField.isAlgebraic_adjoin_simple hx
  have hb : k⟮x⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    (hb ▸ IntermediateField.mem_adjoin_simple_self k x)
  apply Subtype.ext
  apply Units.ext
  rw [restrictRootsOfUnity_coe_apply]
  change σ x = x
  rw [← hc, IsScalarTower.algebraMap_apply k F L, σ.commutes]

/-- The arithmetic determinant-one representation over an algebraically
closed constant field. -/
def geometricTameAction : (L ≃ₐ[F] L) →* SL(2, ZMod N) :=
  tameSLAction E N b hN (restrictRootsOfUnity_eq_of_algClosedConstants (k := k) N)

end Constants

/-- Transport a fine modular marking by the actual Galois action on its two
elliptic torsion points. -/
def conjugateTameMark (σ : L ≃ₐ[F] L)
    (α : (gamma (Spec (.of L)) N).obj (op (weierstrassEllObj (E⁄L)))) :
    (gamma (Spec (.of L)) N).obj (op (weierstrassEllObj (E⁄L))) :=
  let m := fullLevelEquivBasis (E⁄L) N hN
  m.symm ((m α).map (tameLinearAction E N σ))

/-- The transported elliptic torsion basis is the existing modular
change-of-mark operation for the matrix of the arithmetic Galois action. -/
theorem conjugateTameMark_eq_changeMark (σ : L ≃ₐ[F] L)
    (α : (gamma (Spec (.of L)) N).obj (op (weierstrassEllObj (E⁄L)))) :
    conjugateTameMark E N hN σ α =
      changeMark (tameGLAction E N (fullLevelEquivBasis (E⁄L) N hN α) σ) α := by
  apply (fullLevelEquivBasis (E⁄L) N hN).injective
  rw [conjugateTameMark, Equiv.apply_symm_apply, basis_changeMark]
  change _ = (fullLevelEquivBasis (E⁄L) N hN α).map
    ((fullLevelEquivBasis (E⁄L) N hN α).toGL.symm
      ((fullLevelEquivBasis (E⁄L) N hN α).toGL (tameLinearAction E N σ)))
  rw [MulEquiv.symm_apply_apply]

omit [E.IsElliptic] [IsSepClosed L] in
/-- The arithmetic tame action at a prime power is the finite projection of
Tau Ceti's actual Tate-module representation at that prime. -/
theorem tameLinearAction_tateModule_proj (q : ℕ) [Fact q.Prime] (n : ℕ)
    (σ : L ≃ₐ[F] L) (x : TauCeti.TateModule q (E⁄L).toAffine.Point) :
    tameLinearAction E (q ^ n) σ (TauCeti.TateModule.proj n x) =
      TauCeti.TateModule.proj n (E.tateModuleGaloisRepresentation q σ x) := by
  apply Subtype.ext
  rw [tameLinearAction_apply, E.torsionGaloisAction_apply_coe,
    E.pointGaloisAction_apply, E.coe_proj_tateModuleGaloisRepresentation]

#print axioms restrictRootsOfUnity_eq_of_algClosedConstants
#print axioms geometricTameAction
#print axioms conjugateTameMark_eq_changeMark
#print axioms tameLinearAction_apply
#print axioms tameLinearAction_tateModule_proj
#print axioms tameSLAction
#print axioms toGL_tameSLAction

end
end IgusaArithmetic
