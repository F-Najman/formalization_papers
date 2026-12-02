import IgusaCountedCenters

/-! # Descent through the actual structure maps of a tower of curves -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField
namespace IgusaCountedCenters
noncomputable section
universe u

variable {K : Type u} [Field K] {X Y S : Scheme.{u}} [iX : IsIntegral X]
  [iY : IsIntegral Y] [iS : IsIntegral S]
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [S.Over (Spec (.of K))]

/-- Passing up one wild step propagates the bound for failure to descend to the tame base. -/
theorem descent_step (f : X ⟶ Y) [hf : IsDominant f] [f.IsOver (Spec (.of K))]
    (g : Y ⟶ S) [IsDominant g] [g.IsOver (Spec (.of K))]
    (q : X ⟶ S) [IsDominant q] (comm : f ≫ g = q)
    {G : Type} [Group G] {p n s : ℕ} (hp : p.Prime)
    (hq : IgusaResidualGalois.IsQuotient f iX iY hf G p)
    (step : DegreeBound (K := K) f (s * p^(2*(n+1))))
    (prev : DegreeBound (K := K) g (s * p^n)) : DegreeBound (K := K) q (s*p^(n+1)) := by
  subst q
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := IgusaDifferentPlace.functionField_isScalarTower_of_isOver f K
  intro z hz
  by_cases hm : z ∈ Set.range f.functionFieldMap.hom
  · obtain ⟨w,rfl⟩ := hm
    have hw : w ∉ Set.range g.functionFieldMap.hom := by
      rintro ⟨a,rfl⟩
      apply hz
      exact ⟨a, DFunLike.congr_fun (Scheme.Hom.functionFieldAlgHom_comp K f g) a⟩
    have H := Nat.mul_le_mul_right p (prev w hw)
    change _ ≤ 2*Module.finrank K⟮algebraMap Y.functionField X.functionField w⟯ X.functionField
    rw [IntermediateField.finrank_adjoin_simple_algebraMap, hq.fieldExtension.1, pow_succ]
    simpa only [Nat.mul_assoc] using H
  · exact (Nat.mul_le_mul_left s (Nat.pow_le_pow_right hp.pos (by omega : n+1 ≤ 2*(n+1)))).trans (step z hm)

theorem gonality_of_descent (q : X ⟶ S) [hq : IsDominant q] [q.IsOver (Spec (.of K))]
    {G : Type} [Group G] {d b : ℕ} (Q : IgusaResidualGalois.IsQuotient q iX iS hq G d)
    (hX : IsFunctionField K X.functionField) (hS : IsFunctionField K S.functionField)
    (B : DegreeBound (K := K) q b) (hg : 2 * (d * gonality K S.functionField) ≤ b) :
    gonality K X.functionField = d * gonality K S.functionField := by
  let _ := q.functionFieldMap.hom.toAlgebra
  let _ := IgusaDifferentPlace.functionField_isScalarTower_of_isOver q K
  apply Nat.le_antisymm
  · rw [← Q.fieldExtension.1]
    exact gonality_le_finrank_mul_gonality hS
  obtain ⟨z,ht,hz⟩ := exists_finrank_adjoin_eq_gonality hX
  by_cases hm : z ∈ Set.range q.functionFieldMap.hom
  · obtain ⟨w,rfl⟩ := hm
    have hw : Transcendental K w := (transcendental_algebraMap_iff (algebraMap S.functionField X.functionField).injective).mp ht
    rw [← hz]
    change _ ≤ Module.finrank K⟮algebraMap S.functionField X.functionField w⟯ X.functionField
    rw [IntermediateField.finrank_adjoin_simple_algebraMap, Q.fieldExtension.1, mul_comm]
    exact Nat.mul_le_mul_right d (gonality_le_finrank_adjoin hw)
  · have H := hg.trans (B z hm)
    rw [hz] at H
    omega

theorem minimizer_descends (q : X ⟶ S) [hq : IsDominant q] [q.IsOver (Spec (.of K))]
    {G : Type} [Group G] {d b : ℕ} (Q : IgusaResidualGalois.IsQuotient q iX iS hq G d)
    (hS : IsFunctionField K S.functionField) (B : DegreeBound (K := K) q b)
    (hlt : 2 * (d * gonality K S.functionField) < b)
    {z : X.functionField} (hz : Module.finrank K⟮z⟯ X.functionField = gonality K X.functionField) :
    z ∈ Set.range q.functionFieldMap.hom := by
  let _ := q.functionFieldMap.hom.toAlgebra
  let _ := IgusaDifferentPlace.functionField_isScalarTower_of_isOver q K
  by_contra ht
  have H := B z ht
  rw [hz] at H
  have h := gonality_le_finrank_mul_gonality (F' := X.functionField) hS
  rw [Q.fieldExtension.1] at h
  omega

end
end IgusaCountedCenters
