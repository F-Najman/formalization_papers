import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
import Mathlib.Tactic

/-! Rationality at the paper's cusp after changing the marked point from 1/191 to τ/191. -/

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup MulOpposite TauCeti
open TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open scoped MatrixGroups

namespace X1191.FourierRational
noncomputable section

private abbrev G := GL (Fin 2) (ZMod 191)
abbrev changeBasis : G := mapGL (ZMod 191) ModularGroup.S

private theorem swap_diagonal (d : (ZMod 191)ˣ) :
    changeBasis * diagGL ![1, d] = diagGL ![d, 1] * changeBasis := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [changeBasis, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, diagGL]

/-- A full-level arithmetic function invariant under the row stabilizer of (0,1)
has rational Laurent coefficients at infinity after conjugation to the Γ¹ convention. -/
theorem coeff_rational (F : modularFunctionField 191)
    (hF : ∀ g ∈ GL2Mirabolic (ZMod 191), unop (modularFunctionFieldGLAction 191 g) F = F) :
    (unop (modularFunctionFieldGLAction 191 changeBasis) F).val ∈
      coeffSubfield (cuspDatumInftyGamma 191) ⊥ := by
  apply forall_modularFunctionFieldDiagAction_apply_eq_iff.mp
  intro d
  have hm : diagGL ![d, 1] ∈ GL2Mirabolic (ZMod 191) := by
    simp [GL2Mirabolic.mem_iff, diagGL]
  rw [← unop_modularFunctionFieldGLAction_diagGL]
  have h := congrArg (fun g : G ↦ unop (modularFunctionFieldGLAction 191 g) F) (swap_diagonal d)
  simpa only [map_mul, unop_mul, RingAut.mul_apply, hF _ hm] using h

#print axioms coeff_rational
end
end X1191.FourierRational
