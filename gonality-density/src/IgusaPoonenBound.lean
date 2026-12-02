import IgusaAllTameTheorem75
import IgusaGonalityRemarks

/-! # The constant in Remark 7.7(c)

The proper quotient bound is unconditional. The application to an image of a
representation uses the geometric comparison with the sign-enlarged quotient.
-/

open AlgebraicGeometry TauCeti IgusaGonality
open scoped MatrixGroups

namespace IgusaAllTame

variable {k : Type} [Field k] [IsAlgClosed k]
variable {p N : ℕ} [Fact p.Prime] [CharP k p]

/-- The constant required by Poonen's argument bounds twice the index of
every proper modular quotient of gonality at most `d`. -/
theorem poonen_modularQuotient_index_bound (hN : 0 < N) (ht : ¬ p ∣ N)
    (e : ℕ) (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H) {d : ℕ}
    (hd : gonality k (modularQuotient k p N hN ht e H).toScheme.functionField ≤ d) :
    2 * H.index ≤ (24 * (p^2 + 1) * d) / (p - 1) :=
  poonen_index_bound Fact.out (theorem_7_5 k p N hN ht e H hH) hd

end IgusaAllTame

namespace IgusaPoonen

/-- Adjoining a central element whose square is one increases the group by a
factor of at most two. The central element may already be in the subgroup. -/
theorem index_le_two_mul_index_sup_zpowers {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (s : G) (hc : ∀ g : G, Commute s g) (hs : s ^ 2 = 1) :
    H.index ≤ 2 * (H ⊔ Subgroup.zpowers s).index := by
  let Z := Subgroup.zpowers s
  have hc' : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr
    (Subgroup.mem_center_iff.mpr fun g => (hc g).eq.symm)
  let : Z.Normal :=
    ⟨fun z hz g => by
      have h := Subgroup.mem_center_iff.mp (hc' hz) g
      simpa only [h, mul_assoc, mul_inv_cancel, mul_one] using hz⟩
  have hcard : Nat.card Z ≤ 2 := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hs)
  let L := H ⊔ Z
  let f (z : Z) : L ⧸ H.subgroupOf L :=
    QuotientGroup.mk ⟨z, (show Z ≤ L from le_sup_right) z.property⟩
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx : (x : G) ∈ Z ⊔ H := by simpa only [sup_comm] using x.property
    obtain ⟨z, hz, y, hy, hxy⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    refine ⟨⟨z, hz⟩, Quotient.sound ?_⟩
    apply QuotientGroup.leftRel_apply.mpr
    change z⁻¹ * (x : G) ∈ H
    simpa only [← hxy, ← mul_assoc, inv_mul_cancel, one_mul] using hy
  have hrel : H.relIndex (H ⊔ Z) ≤ 2 :=
    (Nat.card_le_card_of_surjective f hf).trans hcard
  rw [← Subgroup.relIndex_mul_index (show H ≤ H ⊔ Z from le_sup_left)]
  exact Nat.mul_le_mul_right _ hrel

private theorem diagonalSign_commute {p e N : ℕ} (g : LevelGroup p e N) :
    Commute (diagonalSign p e N) g := by
  show diagonalSign p e N * g = g * diagonalSign p e N
  exact Prod.ext (mul_comm _ _) (by simp)

private theorem diagonalSign_sq (p e N : ℕ) : diagonalSign p e N ^ 2 = 1 := by
  rw [pow_two]
  exact Prod.ext (by simp) (by simp)

/-- The subgroup obtained by allowing the diagonal sign in the chosen level structure. -/
abbrev signEnlargement {p e N : ℕ} (H : Subgroup (LevelGroup p e N)) :
    Subgroup (LevelGroup p e N) :=
  H ⊔ Subgroup.zpowers (diagonalSign p e N)

/-- The finite-level image bound from a function field of gonality at most `d`
dominating the proper quotient for the sign-enlarged image. -/
theorem image_index_bound {k F A : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Group A]
    {p e N : ℕ} [Fact p.Prime] [CharP k p] (hN : 0 < N) (ht : ¬ p ∣ N)
    (ρ : A →* LevelGroup p e N) (hF : IsFunctionField k F) {d : ℕ} (hd : gonality k F ≤ d)
    (j : (IgusaAllTame.modularQuotient k p N hN ht e (signEnlargement ρ.range)).toScheme.functionField →ₐ[k] F) :
    ρ.range.index ≤ (24 * (p^2 + 1) * d) / (p - 1) := by
  let Q := IgusaAllTame.modularQuotient k p N hN ht e (signEnlargement ρ.range)
  let : Algebra Q.toScheme.functionField F := j.toRingHom.toAlgebra
  let : IsScalarTower k Q.toScheme.functionField F :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let : Algebra.IsAlgebraic Q.toScheme.functionField F :=
    IsFunctionField.isAlgebraic_of_isFunctionField Scheme.IsCurveOver.isFunctionField hF
  let : Algebra.EssFiniteType k F := hF.essFiniteType
  let : Algebra.EssFiniteType Q.toScheme.functionField F :=
    Algebra.EssFiniteType.of_comp k _ _
  let : FiniteDimensional Q.toScheme.functionField F :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hq : gonality k Q.toScheme.functionField ≤ d :=
    (gonality_le_gonality_of_finiteDimensional (k := k) (F := Q.toScheme.functionField) (F' := F)).trans hd
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact (index_le_two_mul_index_sup_zpowers ρ.range _ diagonalSign_commute (diagonalSign_sq p e N)).trans
    (IgusaAllTame.poonen_modularQuotient_index_bound hN ht e _
      ((show Subgroup.zpowers (diagonalSign p e N) ≤ signEnlargement ρ.range from le_sup_right)
        (Subgroup.mem_zpowers _)) hq)

#print axioms IgusaAllTame.poonen_modularQuotient_index_bound
#print axioms image_index_bound

end IgusaPoonen
