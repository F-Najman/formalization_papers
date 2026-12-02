import IgusaModularJDegree

/-! # Exact relative degree and transport of the principal j-degree -/
open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryOrdinary IgusaAuxiliaryModuli
open IgusaAuxiliaryCurve IgusaAuxiliaryDescent IgusaTameAction
open scoped MatrixGroups IntermediateField
namespace IgusaModularDegree
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero N] [NeZero M]
    [Fact p.Prime] [CharP K p] (T : Mark K p M)
    (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3N : 3 ≤ N)

local notation "red" => tameReduction p 0 hNM
local notation "ρ" => T.tameFieldAction (Theorem12.tameComponent_stable T)
local notation "U" => reduceMark T hNM hN h3N
local notation "j" => tamePullback T hNM hN h3N

private theorem sign_order {a p e : ℕ} (h : 3 ≤ a) : orderOf (diagonalSign p e a) = 2 := by
  apply orderOf_eq_prime _ (diagonalSign_ne_one h)
  ext <;> simp [diagonalSign, sq]

/-- Over a fine retained level no nonidentity sign belongs to the tame
congruence kernel. Its order is the geometric degree of the forgetful map. -/
theorem tame_refinement_degree :
    Module.finrank (j).fieldRange T.base.functionField = Nat.card (red).ker := by
  let ψ := (ρ).subgroupMap (red).ker
  have hi : Function.Injective ψ := by
    apply (MonoidHom.ker_eq_bot_iff ψ).mp
    apply le_antisymm _ bot_le
    intro g hg
    have hg' : g.1 ∈ (ρ).ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    rw [IgusaTameKernel.tame_kernel_all] at hg'
    obtain ⟨m,hm⟩ := hg'
    have h := g.property
    change red g.1 = 1 at h
    rw [← hm, map_zpow, tameReduction_diagonalSign, ← orderOf_dvd_iff_zpow_eq_one,
      sign_order h3N] at h
    apply Subtype.ext
    change g.1 = 1
    rwa [← hm, ← orderOf_dvd_iff_zpow_eq_one, sign_order T.fine]
  let A := (red).ker.map (ρ)
  let : Finite A := Finite.of_surjective ψ ((ρ).subgroupMap_surjective _)
  let : Fintype A := Fintype.ofFinite _
  rw [tamePullback_fieldRange]
  change Module.finrank (IntermediateField.fixedField A) T.base.functionField = _
  rw [← Nat.card_congr (Equiv.ofBijective ψ ⟨hi,(ρ).subgroupMap_surjective _⟩).symm,
    Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card A T.base.functionField

omit [IsAlgClosed K] [CharP K p] [Fact p.Prime] in
theorem tamePullback_j : (j) (tameJ (U)) = tameJ T := by
  let f := forgetMarkedFamily T hNM hN h3N
  have : Surjective (tameProjection T (U) f) := surjective_forgetMarkedBase T hNM hN h3N
  exact tameJ_naturality T (U) f

/-- The expected principal degree holds downstairs exactly when it holds
upstairs. This compares the specified elliptic j-invariants. -/
theorem refinement_j_degree_iff :
    Module.finrank K⟮tameJ T⟯ T.base.functionField = principalIndex M ↔
      Module.finrank K⟮tameJ (U)⟯ (U).base.functionField = principalIndex N := by
  rw [← tamePullback_j T hNM hN h3N, degree_pullback, tame_refinement_degree,
    ← card_reductionKernel_mul_index (p := p) hNM h3N T.fine, mul_comm (Nat.card _)]
  exact Nat.mul_left_inj (Nat.card_pos (α := (red).ker)).ne'

#print axioms tame_refinement_degree
#print axioms refinement_j_degree_iff
end
end IgusaModularDegree
