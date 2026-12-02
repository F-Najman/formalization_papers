import IgusaAbsoluteCenter
import IgusaTransportedPlace
import IgusaWildDegreeCount

/-! # Degree bounds from all supersingular marks on a specified component -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass
open scoped IntermediateField
namespace IgusaCountedCenters
noncomputable section
universe u

/-- Twice the degree of any function which does not descend is at least the indicated
integer. The function field inclusion is the pullback along the morphism. -/
def DegreeBound {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))] (f : X ⟶ Y) [IsDominant f] (b : ℕ) : Prop :=
  ∀ z : X.functionField, z ∉ Set.range f.functionFieldMap.hom →
    b ≤ 2 * Module.finrank K⟮z⟯ X.functionField

private theorem transc_of_non_descent {K F L : Type*} [Field K] [IsAlgClosed K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    {z : L} (hz : z ∉ Set.range (algebraMap F L)) : Transcendental K z := by
  intro halg
  let _ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hm := IntermediateField.mem_adjoin_simple_self K z
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K⟮z⟯] at hm
  obtain ⟨a,ha⟩ := hm
  exact hz ⟨algebraMap K F a, (IsScalarTower.algebraMap_apply K F L a).symm.trans ha⟩

theorem wild {K : Type u} [Field K] [IsAlgClosed K] {X Y T : Scheme.{u}}
    [iX : IsIntegral X] [iY : IsIntegral Y] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [X.IsSeparated] (f : X ⟶ Y) [hf : IsDominant f] [f.IsOver (Spec (.of K))]
    (π : X ⟶ T) {ι : Type*} (pt : ι → T) (inj : Function.Injective pt)
    {G : Type} [Group G] (p n : ℕ) (hp : p.Prime)
    (hX : IsFunctionField K X.functionField) (hY : IsFunctionField K Y.functionField)
    (hq : IgusaResidualGalois.IsQuotient f iX iY hf G p)
    (H : ∀ i, IgusaTransportedPlace.HasWildCenter (K := K) f π (pt i) ((p-1)*p^(n+1)*p^(n+1))) :
    DegreeBound (K := K) f (Nat.card ι * p^(2*(n+1))) := by
  classical
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  let _ := hq.fieldExtension.2
  let _ : FiniteDimensional Y.functionField X.functionField :=
    Module.finite_of_finrank_pos (hq.fieldExtension.1.trans_gt hp.pos)
  have ex (i : ι) := H i
  choose fin sep c v Hc using ex
  have hi : Function.Injective c := fun i j he => inj ((Hc i).1.symm.trans ((congrArg π he).trans (Hc j).1))
  let _ := v
  intro z hz
  exact IgusaWildDegreeBound.bound_of_centers c hi hY hX p n hp hq.fieldExtension.1
    (fun i => ⟨(Hc i).2.1, by rw [(Hc i).2.2, two_mul, pow_add, Nat.mul_assoc]⟩)
    (transc_of_non_descent (F := Y.functionField) hz) hz

theorem tame {K : Type u} [Field K] [IsAlgClosed K] {X Y T : Scheme.{u}}
    [iX : IsIntegral X] [iY : IsIntegral Y] [X.IsSeparated]
    (f : X ⟶ Y) [hf : IsDominant f] (i : Y ⟶ T) (m : Y ⟶ Spec (.of K))
    {ι : Type*} (pt : ι → T) (inj : Function.Injective pt) {G : Type} [Group G]
    (p d : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hX : let _ : X.Over (Spec (.of K)) := ⟨f ≫ m⟩; IsFunctionField K X.functionField)
    (hq : IgusaResidualGalois.IsQuotient f iX iY hf G d)
    (H : ∀ t, IgusaAbsoluteCenter.HasCenter f i m (pt t)) :
    let _ : X.Over (Spec (.of K)) := ⟨f ≫ m⟩
    DegreeBound (K := K) f (Nat.card ι) := by
  classical
  let _ : X.Over (Spec (.of K)) := ⟨f ≫ m⟩
  let _ : Y.Over (Spec (.of K)) := ⟨m⟩
  let _ : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  let _ := hq.fieldExtension.2
  let _ : FiniteDimensional Y.functionField X.functionField :=
    Module.finite_of_finrank_pos (hq.fieldExtension.1.trans_gt hd)
  dsimp only
  intro z hz
  cases finite_or_infinite ι with
  | inr hinf => simp
  | inl hfin =>
    let _ := Fintype.ofFinite ι
    choose c v hc using H
    let _ := v
    let embed : ι ↪ Place K X.functionField :=
      ⟨fun t => X.toPlace (k := K) (c t), fun t u he => inj ((hc t).1.symm.trans
        ((congrArg (fun z => i (f z)) (toPlace_eq_iff.mp he)).trans (hc u).1))⟩
    let S := Finset.univ.map embed
    have Htot : ∀ P ∈ S, P.IsTotallyRamified Y.functionField := by
      intro P hP
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hP
      exact (hc t).2
    have b := IgusaDegreeDescent.igusa_step_degree_bound hX (p := p) (r := 0)
      hp (transc_of_non_descent (F := Y.functionField) hz) hz S Htot (by omega) (by intros; omega)
    simpa [S, Nat.card_eq_fintype_card] using b

/-- The different has finite support, so a separated transition with the indicated wild
centers has only finitely many distinct marked base points. -/
theorem finite_of_wild {K : Type u} [Field K] [IsAlgClosed K] {X Y T : Scheme.{u}}
    [iX : IsIntegral X] [iY : IsIntegral Y] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [X.IsSeparated] (f : X ⟶ Y) [hf : IsDominant f] [f.IsOver (Spec (.of K))]
    (π : X ⟶ T) {ι : Type*} (pt : ι → T) (inj : Function.Injective pt)
    {G : Type} [Group G] (p n : ℕ) (hp : p.Prime)
    (hY : IsFunctionField K Y.functionField) (hq : IgusaResidualGalois.IsQuotient f iX iY hf G p)
    (H : ∀ i, IgusaTransportedPlace.HasWildCenter (K := K) f π (pt i) ((p-1)*p^(n+1)*p^(n+1))) :
    Finite ι := by
  classical
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  let _ := hq.fieldExtension.2
  let _ : FiniteDimensional Y.functionField X.functionField :=
    Module.finite_of_finrank_pos (hq.fieldExtension.1.trans_gt hp.pos)
  choose fin sep c v Hc using H
  let _ := v
  let S := IgusaWildDegreeBound.places (L := X.functionField) hY p n hp
  let e (t : ι) : S := ⟨X.toPlace (k := K) (c t), (IgusaWildDegreeBound.mem_places hY p n hp _).mpr
    ⟨(Hc t).2.1, by rw [(Hc t).2.2, two_mul, pow_add, Nat.mul_assoc]⟩⟩
  exact Finite.of_injective e fun a b he => inj ((Hc a).1.symm.trans
    ((congrArg π (toPlace_eq_iff.mp (congrArg Subtype.val he))).trans (Hc b).1))

end
end IgusaCountedCenters
