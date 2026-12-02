import IgusaArithmeticTameReduction
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Change of torsion basis for the arithmetic image bound -/

open TauCeti WeierstrassCurve
open scoped MatrixGroups WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The basis-change conjugation on determinant-one matrices. -/
def tameBasisConjugation {N : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod N) V]
    (B C : Module.Basis (Fin 2) (ZMod N) V) : SL(2, ZMod N) ≃* SL(2, ZMod N) :=
  let u := B.toGL (B.equiv C (Equiv.refl _))
  Matrix.SpecialLinearGroup.toGLKerEquiv.trans
    ((MulAut.conjNormal u).symm.trans Matrix.SpecialLinearGroup.toGLKerEquiv.symm)

attribute [local instance] Classical.decEq

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable {N : ℕ} [NeZero N] (hN : (N : L) ≠ 0)
variable (B C : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ)))

/-- The actual arithmetic action in two torsion bases is related by
conjugation inside the determinant-one group. -/
theorem geometricTameAction_changeBasis (σ : L ≃ₐ[F] L) :
    geometricTameAction (k := k) E N C hN σ =
      tameBasisConjugation B C (geometricTameAction (k := k) E N B hN σ) := by
  let e := B.equiv C (Equiv.refl _)
  let u := B.toGL e
  let A := tameLinearAction E N σ
  have he : B.map e = C := by simp [e]
  apply Matrix.SpecialLinearGroup.toGL_injective
  let t := (MulAut.conjNormal u).symm
    (Matrix.SpecialLinearGroup.toGLKerEquiv (geometricTameAction (k := k) E N B hN σ))
  have hu : Matrix.SpecialLinearGroup.toGL (tameBasisConjugation B C
      (geometricTameAction (k := k) E N B hN σ)) = t.val :=
    congrArg Subtype.val (MulEquiv.apply_symm_apply Matrix.SpecialLinearGroup.toGLKerEquiv t)
  rw [hu]
  dsimp only [t]
  rw [MulAut.conjNormal_symm_apply]
  have hB := toGL_tameSLAction E N B hN
    (restrictRootsOfUnity_eq_of_algClosedConstants (k := k) N) σ
  have hC := toGL_tameSLAction E N C hN
    (restrictRootsOfUnity_eq_of_algClosedConstants (k := k) N) σ
  change Matrix.SpecialLinearGroup.toGL (geometricTameAction (k := k) E N C hN σ) =
    u⁻¹ * Matrix.SpecialLinearGroup.toGL (geometricTameAction (k := k) E N B hN σ) * u
  rw [show Matrix.SpecialLinearGroup.toGL (geometricTameAction (k := k) E N C hN σ) =
    tameGLAction E N C σ from hC,
    show Matrix.SpecialLinearGroup.toGL (geometricTameAction (k := k) E N B hN σ) =
      tameGLAction E N B σ from hB]
  change C.toGL A = u⁻¹ * B.toGL A * u
  rw [show u⁻¹ * B.toGL A * u = B.toGL (e⁻¹ * A * e) by
    simp only [u, map_inv, map_mul]]
  rw [← he]
  apply Units.ext
  ext i j
  rw [Module.Basis.coe_toGL, Module.Basis.coe_toGL, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  rfl

#print axioms tameBasisConjugation
#print axioms geometricTameAction_changeBasis

end
end IgusaArithmetic
