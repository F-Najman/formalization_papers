import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
import Mathlib.Tactic.NormNum.Prime

/-! The stabilizer of the torsion label `(0,1)` under the right action on row vectors. -/

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup

namespace X1191.RowDiamond

abbrev group := GL2Mirabolic (ZMod 191)

/-- The row convention used by the full-level modular function action. -/
theorem mem_iff_fixes_row (g : GL (Fin 2) (ZMod 191)) :
    g ∈ group ↔ (![0, 1] : Fin 2 → ZMod 191) ᵥ* g.val = ![0, 1] := by
  rw [GL2Mirabolic.mem_iff, funext_iff, Fin.forall_fin_two]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem le_borel : group ≤ GL2Borel (ZMod 191) :=
  fun _ h ↦ GL2Borel.mem_iff.mpr (GL2Mirabolic.mem_iff.mp h).1

theorem comap_eq_gammaOne : group.comap (mapGL (ZMod 191)) = Gamma1 191 :=
  comap_mapGL_GL2Mirabolic 191

theorem signed_le : group.adjoinNegOne ≤ GL2Borel (ZMod 191) := by
  intro g hg
  rcases hg with h | h
  · exact le_borel h
  · simpa using (GL2Borel (ZMod 191)).mul_mem GL2Borel.neg_one_mem (le_borel h)

/-- Adding the central sign gives the index of the effective forgetful map. -/
theorem signed_index : group.adjoinNegOne.relIndex (GL2Borel (ZMod 191)) = 95 := by
  have hp : Nat.Prime 191 := by norm_num
  have h := Subgroup.relIndex_mul_index signed_le
  have hb := projectiveIndex_GL2Borel_zmod_prime hp
  rw [Subgroup.projectiveIndex_eq_index GL2Borel.neg_one_mem] at hb
  have hg := two_mul_projectiveIndex_GL2Mirabolic_zmod 191 (by decide)
  rw [Gamma1_prime_index 191 hp, Subgroup.projectiveIndex_def] at hg
  rw [hb] at h
  change group.adjoinNegOne.relIndex (GL2Borel (ZMod 191)) * 192 = group.adjoinNegOne.index at h
  change 2 * group.adjoinNegOne.index = 36480 at hg
  omega

end X1191.RowDiamond
