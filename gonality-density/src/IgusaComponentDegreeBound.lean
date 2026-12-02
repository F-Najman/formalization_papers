import IgusaComponentPlace
import IgusaWildDegreeBound

/-! # The non-descent degree bound on a marked modular component -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass
open scoped IntermediateField
namespace IgusaComponentDegreeBound
noncomputable section
universe u

/-- A rational function which does not descend has at least half the square of the lower level as degree. -/
def NonDescentBound {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))] (f : X ⟶ Y) [IsDominant f] (p n : ℕ) : Prop :=
  ∀ z : X.functionField, z ∉ Set.range f.functionFieldMap.hom →
    p^(2*(n+1)) ≤ 2 * Module.finrank K⟮z⟯ X.functionField

theorem of_wild_place {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    [iX : IsIntegral X] [iY : IsIntegral Y] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    {B C : Type u} [CommRing B] [CommRing C]
    (f : X ⟶ Y) [hf : IsDominant f] [f.IsOver (Spec (.of K))]
    (jB : Spec (.of B) ⟶ Y) [IsDominant jB] [IsPreimmersion jB]
    (jC : Spec (.of C) ⟶ X) [IsDominant jC] [IsPreimmersion jC]
    {G : Type} [Group G] (p n : ℕ) (hp : p.Prime)
    (hX : IsFunctionField K X.functionField) (hY : IsFunctionField K Y.functionField)
    (hq : IgusaResidualGalois.IsQuotient f iX iY hf G p)
    (H : IgusaComponentPlace.HasWildPlace (K := K) f jB jC ((p-1)*p^(n+1)*p^(n+1))) :
    NonDescentBound (K := K) f p n := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  obtain ⟨hb,hc,vb,vc,fin,sep,_,htot,_,_,hdif⟩ := H
  let _ := hq.fieldExtension.2
  intro z hz
  have ht : Transcendental K z := by
    intro halg
    let _ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hm := IntermediateField.mem_adjoin_simple_self K z
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K⟮z⟯] at hm
    obtain ⟨a, ha⟩ := hm
    exact hz ⟨algebraMap K Y.functionField a,
      (IsScalarTower.algebraMap_apply K Y.functionField X.functionField a).symm.trans ha⟩
  exact IgusaWildDegreeBound.one_place_bound hY hX p n hp hq.fieldExtension.1 _ htot hdif ht hz

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

/-- The non-descent bound on the component classified by this marked geometric point. -/
def BoundAt (n : ℕ) : Prop :=
    let x := classifyFullLevel β (closedPoint K)
    let X := IgusaComponentTower.X K N hN hlevel x p (n+1)
    let Y := IgusaComponentTower.X K N hN hlevel x p n
    let iX : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β (n+1)
    let iY : IsIntegral Y := componentPrimitive_integral K N hN hlevel p V hss β n
    let hf := IgusaIntegralCover.forget_dominant (componentFamily K N hN hlevel x).curve p
      (componentChar K N hN hlevel x p) n
    @NonDescentBound K _ X Y iX iY (IgusaComponentTower.levelOver K N hN hlevel x p (n+1))
      (IgusaComponentTower.f K N hN hlevel x p n) hf p n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The contribution in Lemma 7.3 of the marked supersingular branch of the modular curve.
Here the upper level is p^(n+2) and the lower level is p^(n+1). -/
theorem marked_bound (n : ℕ) : BoundAt K N hN hlevel p V hss β n := by
  let x := classifyFullLevel β (closedPoint K)
  let X := IgusaComponentTower.X K N hN hlevel x p (n+1)
  let Y := IgusaComponentTower.X K N hN hlevel x p n
  let iX : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β (n+1)
  let iY : IsIntegral Y := componentPrimitive_integral K N hN hlevel p V hss β n
  let hf := IgusaIntegralCover.forget_dominant (componentFamily K N hN hlevel x).curve p
    (componentChar K N hN hlevel x p) n
  exact @of_wild_place K _ _ X Y iX iY (IgusaComponentTower.levelOver K N hN hlevel x p (n+1))
    (IgusaComponentTower.levelOver K N hN hlevel x p n)
    (IgusaComponentTower.B K N hN hlevel x p n) (IgusaComponentTower.B K N hN hlevel x p (n+1)) _ _
    (IgusaComponentTower.f K N hN hlevel x p n) hf (IgusaComponentTower.forget_over K N hN hlevel x p n)
    (IgusaComponentTower.j K N hN hlevel x p n) (IgusaComponentTower.j_dominant K N hN hlevel x p n)
    (IgusaComponentTower.j_preimmersion K N hN hlevel x p n)
    (IgusaComponentTower.j K N hN hlevel x p (n+1)) (IgusaComponentTower.j_dominant K N hN hlevel x p (n+1))
    (IgusaComponentTower.j_preimmersion K N hN hlevel x p (n+1)) (IgusaOrdinaryCongruence.transitionKernel p n) _ p n Fact.out
    (@IgusaComponentTower.oneVariable K _ N _ hN hlevel x p _ _ (n+1) iX)
    (@IgusaComponentTower.oneVariable K _ N _ hN hlevel x p _ _ n iY)
    (IgusaComponentFields.transition N hN hlevel p V hss β n)
    (IgusaComponentPlace.wild_place K N hN hlevel p V hss β n)

end
end IgusaComponentDegreeBound
