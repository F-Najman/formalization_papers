import IgusaComponentPlace
import IgusaComponentTransport

/-! # Wild places on a component selected by another mark -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass IgusaPrimitiveDivisor IgusaPrimitiveChart

namespace IgusaTransportedPlace

noncomputable section

universe u

/-- A point above a specified base point whose associated place is totally ramified
with the given different exponent. The function field algebra is induced by the step. -/
def HasWildCenter {K : Type u} [Field K] {X Y S : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of K))]
    (π : X ⟶ S) (y : S) (d : ℕ) : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := functionField_isScalarTower_of_isOver f K
  ∃ (_ : FiniteDimensional Y.functionField X.functionField)
    (_ : Algebra.IsSeparable Y.functionField X.functionField)
    (z : X) (hz : IsDiscreteValuationRing (X.presheaf.stalk z)),
    letI := hz
    let P := X.toPlace (k := K) z
    π z = y ∧ P.IsTotallyRamified Y.functionField ∧ P.differentExponent K Y.functionField = d

private theorem HasWildCenter.of_wild_place {K : Type u} [Field K]
    {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    {B C : Type u} [CommRing B] [CommRing C]
    (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of K))]
    (jB : Spec (.of B) ⟶ Y) [IsDominant jB] [IsPreimmersion jB]
    (jC : Spec (.of C) ⟶ X) [IsDominant jC] [IsPreimmersion jC]
    (π : X ⟶ S) (y : S) (d : ℕ) (H : IgusaComponentPlace.HasWildPlace (K := K) f jB jC d)
    (hcenter : ∀ [IsLocalRing C], π (jC (closedPoint C)) = y) :
    HasWildCenter (K := K) f π y d := by
  obtain ⟨b, c, vb, vc, fin, sep, _, htot, _, _, hdiff⟩ := H
  let _ : IsDomain C := c
  let _ : IsDiscreteValuationRing C := vc
  exact ⟨fin, sep, jC (closedPoint C), stalk_isDiscreteValuationRing_of_localModel jC,
    hcenter, htot, hdiff⟩

private abbrev FamilyOn {K : Type u} [Field K] {N : ℕ} [NeZero N]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (U : (fullLevelScheme K N).Opens) :=
  (universalFamily K N hN hlevel).baseChangeFunctor.obj (Over.mk U.ι)

private abbrev charOn {K : Type u} [Field K] {N p : ℕ} [NeZero N] [CharP K p]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (U : (fullLevelScheme K N).Opens) :=
  Scheme.natCast_eq_zero_of_hom (FamilyOn hN hlevel U).structureMap
    (Scheme.natCast_spec_eq_zero (p := p) (.of K))

private abbrev LevelOn {K : Type u} [Field K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (U : (fullLevelScheme K N).Opens) (n : ℕ) :=
  (primitiveIdeal (FamilyOn hN hlevel U).curve p (charOn (p := p) hN hlevel U) n).subscheme

private abbrev projectionOn {K : Type u} [Field K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (U : (fullLevelScheme K N).Opens) (n : ℕ) :=
  structureMap (FamilyOn hN hlevel U).curve p (charOn (p := p) hN hlevel U) n ≫ U.ι

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The wild-center predicate can be expressed using only the open as the tower parameter. -/
private def WildCenterOn {K : Type u} [Field K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (U : (fullLevelScheme K N).Opens) (n : ℕ) (y : fullLevelScheme K N)
    [IsIntegral (LevelOn (p := p) hN hlevel U n)]
    [IsIntegral (LevelOn (p := p) hN hlevel U (n + 1))] : Prop :=
  let F := (FamilyOn hN hlevel U).curve
  let h := charOn (p := p) hN hlevel U
  let m := U.ι ≫ (fullLevelSchemeOver K N hN hlevel).hom
  let f := primitiveForget F p h n
  letI : (LevelOn (p := p) hN hlevel U n).Over (Spec (.of K)) :=
    ⟨structureMap F p h n ≫ m⟩
  letI : (LevelOn (p := p) hN hlevel U (n + 1)).Over (Spec (.of K)) :=
    ⟨structureMap F p h (n + 1) ≫ m⟩
  letI := IgusaIntegralCover.forget_dominant F p h n
  letI : f.IsOver (Spec (.of K)) := ⟨
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (Over.w (IgusaChartAction.residualForget F p h n)))⟩
  HasWildCenter (K := K) f (projectionOn (p := p) hN hlevel U (n + 1)) y
    ((p - 1) * p ^ (n + 1) * p ^ (n + 1))

private theorem wildCenterOn_congr {K : Type u} [Field K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (n : ℕ)
    (y : fullLevelScheme K N) {U W : (fullLevelScheme K N).Opens}
    [IsIntegral (LevelOn (p := p) hN hlevel U n)]
    [IsIntegral (LevelOn (p := p) hN hlevel U (n + 1))]
    [IsIntegral (LevelOn (p := p) hN hlevel W n)]
    [IsIntegral (LevelOn (p := p) hN hlevel W (n + 1))]
    (h : U = W) (H : WildCenterOn (p := p) hN hlevel W n y) :
    WildCenterOn (p := p) hN hlevel U n y := by
  subst W
  exact H

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

include hss in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each marked supersingular point on the selected full-level component
contributes a totally ramified wild place on the tower over that component. -/
theorem wild_center (x : fullLevelScheme K N)
    (hy : classifyFullLevel β (closedPoint K) ∈ componentOpen K N hN hlevel x)
    (n : ℕ)
    [iY : IsIntegral (IgusaComponentTower.X K N hN hlevel x p n)]
    [iX : IsIntegral (IgusaComponentTower.X K N hN hlevel x p (n + 1))] :
    let f := IgusaComponentTower.f K N hN hlevel x p n
    letI : IsDominant f := IgusaIntegralCover.forget_dominant
      (componentFamily K N hN hlevel x).curve p (componentChar K N hN hlevel x p) n
    HasWildCenter (K := K) f
      (componentPrimitiveMap K N hN hlevel x p (n + 1) ≫ componentInclusion K N hN hlevel x)
      (classifyFullLevel β (closedPoint K)) ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) := by
  let y := classifyFullLevel β (closedPoint K)
  let U := componentOpen K N hN hlevel x
  let W := componentOpen K N hN hlevel y
  let _ : IsIntegral (IgusaComponentTower.X K N hN hlevel y p n) :=
    componentPrimitive_integral K N hN hlevel p V hss β n
  let _ : IsIntegral (IgusaComponentTower.X K N hN hlevel y p (n + 1)) :=
    componentPrimitive_integral K N hN hlevel p V hss β (n + 1)
  let f := IgusaComponentTower.f K N hN hlevel y p n
  let _ : IsDominant f := IgusaIntegralCover.forget_dominant
    (componentFamily K N hN hlevel y).curve p (componentChar K N hN hlevel y p) n
  let π := componentPrimitiveMap K N hN hlevel y p (n + 1) ≫
    componentInclusion K N hN hlevel y
  have H := IgusaComponentPlace.wild_place K N hN hlevel p V hss β n
  have Hy : HasWildCenter (K := K) f π y ((p - 1) * p ^ (n + 1) * p ^ (n + 1)) :=
    HasWildCenter.of_wild_place f (IgusaComponentTower.j K N hN hlevel y p n)
      (IgusaComponentTower.j K N hN hlevel y p (n + 1)) π y _ H
      (fun [hC : IsLocalRing (IgusaComponentTower.B K N hN hlevel y p (n + 1))] ↦
        IgusaComponentTower.j_center K N hN hlevel y p (n + 1))
  have he : U = W := componentOpen_eq_of_mem K N hN hlevel hy
  exact wildCenterOn_congr (p := p) hN hlevel n y (U := U) (W := W) he Hy

#print axioms wild_center

end
end IgusaTransportedPlace
