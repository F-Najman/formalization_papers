import IgusaTameConnectedLift
import IgusaTameCuspInertiaField
import IgusaTameDiagonalMass
import IgusaTameFirstVectorOrbit

/-! # The connected components detected by the fibre at a unipotent-fixed point -/
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaPrincipalMass IgusaMarkedTower IgusaFullLevelUniversal
open IgusaTameConnected IgusaTameForgetOne IgusaTameCuspInertia
open scoped MatrixGroups
namespace IgusaTameComponents
noncomputable section
variable {K : Type} [Field K] {N : ℕ} [NeZero N] (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)
private abbrev X := fullLevelScheme K N
private abbrev h3 := (by decide : 3 ≤ 4).trans h4
private abbrev P := ModuliProblem.gamma (Spec (.of K)) N

/-- It suffices to classify the lifts of a single geometric point of Y₁(N):
every connected component of the finite étale cover meets that fibre. -/
theorem diagonalOrbit_of_geometric_fibre [ConnectedSpace (NajmanSupersingular.YOneModel.geometricCurve N K)]
    {L : Type} [Field L] [IsAlgClosed L] (a : Spec (.of L) ⟶ X (K := K) (N := N))
    (hfib : ∀ b : Spec (.of L) ⟶ X, b ≫ forgetOne K N hN h4 = a ≫ forgetOne K N hN h4 →
      ∃ d : (ZMod N)ˣ, (diagIso hN (h3 h4) d).hom (a (closedPoint L)) = b (closedPoint L)) :
    DiagonalOrbit hN (h3 h4) (a (closedPoint L)) := by
  let m : X ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN (h3 h4)).hom
  have : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K N hN (h3 h4)
  have : Smooth m := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian (X (K := K) (N := N)) := LocallyOfFiniteType.isLocallyNoetherian m
  have : LocallyConnectedSpace (X (K := K) (N := N)) := locallyConnectedSpace_of_isLocallyNoetherian _
  let f := forgetOne K N hN h4
  obtain ⟨hfin,het⟩ := finiteEtale_forgetOne hN h4
  let : IsFinite f := hfin
  let : Etale f := het
  intro x
  obtain ⟨b,hb,hx⟩ := exists_geomPoint_lift_on_component f x (a ≫ f)
  obtain ⟨d,hd⟩ := hfib b hb
  exact ⟨d,hd ▸ hx ⟨closedPoint L,rfl⟩⟩

/-- One geometric point above any given point of the full-level scheme. -/
private abbrev closureAt (c : X (K := K) (N := N)) := AlgebraicClosure ((fullLevelScheme K N).residueField c)
private def geometricLift (c : X (K := K) (N := N)) : Spec (.of (closureAt (K := K) (N := N) c)) ⟶ fullLevelScheme K N :=
  Spec.map (CommRingCat.ofHom (algebraMap ((fullLevelScheme K N).residueField c) (closureAt c))) ≫
    (fullLevelScheme K N).fromSpecResidueField c

private theorem geometricLift_center (c : X (K := K) (N := N)) : geometricLift (K := K) (N := N) c (closedPoint _) = c := by
  exact (fullLevelScheme K N).fromSpecResidueField_apply c _

/-- For connected Y₁(N), the diagonal translates of an upper-unipotent-fixed
point meet every component of Y(N). -/
theorem diagonalOrbit_of_unipotent_fixed
    [ConnectedSpace (NajmanSupersingular.YOneModel.geometricCurve N K)]
    (c : X (K := K) (N := N))
    (hc : ∀ r : ZMod N, (schemeIso hN (h3 h4) (upperUnipotent r)).hom c = c)
    :
    DiagonalOrbit hN (h3 h4) c := by
  let L := closureAt (K := K) (N := N) c
  let a := geometricLift (K := K) (N := N) c
  have ha : a (closedPoint L) = c := geometricLift_center c
  rw [← ha]
  apply diagonalOrbit_of_geometric_fibre hN h4 a
  intro b hb
  let U := universalFamily K N hN (h3 h4)
  let q := U.baseChangeFunctorHom (Over.mk a)
  let E := U.baseChangeFunctor.obj (Over.mk a)
  let α := P.map q.op (universalMark K N hN (h3 h4))
  have hα : classifyFullLevel (X := E) α = a := by
    change classifyFullLevel (P.map q.op (universalMark K N hN (h3 h4))) = _
    rw [classifyFullLevel_map, classify_universalMark]
    exact Category.comp_id _
  have hb' : b ≫ forgetOne K N hN h4 = classifyFirstMark hN h4 α := by
    rw [← classifyFullLevel_forgetOne, hα]
    exact hb
  obtain ⟨β,hβ,hβ₁⟩ := exists_mark_of_forgetOne_fibre hN h4 α b hb'
  have hL : (N : L) ≠ 0 := by
    let s : Spec (.of L) ⟶ Spec (.of K) := E.structureMap
    simpa only [map_natCast] using (_root_.map_ne_zero (Spec.preimage s).hom).mpr hN
  have H : ∃ (r : ZMod N) (d : (ZMod N)ˣ),
      changeMark (E := E) (upperUnipotent r * secondDiagonal N d) α = β :=
    IgusaTameFirstVectorOrbit.exists_upperUnipotent_mul_secondDiagonal_changeMark
      hN hL E.structureMap E.curve α β hβ₁
  obtain ⟨r,d,hg⟩ := H
  refine ⟨d,?_⟩
  let g := upperUnipotent r * secondDiagonal N d
  have hm : a ≫ (schemeIso hN (h3 h4) g).hom = b := by
    exact (congrArg (· ≫ (schemeIso hN (h3 h4) g).hom) hα.symm).trans
      ((classify_changeMark (E := E) hN (h3 h4) g α).symm.trans
        ((congrArg (fun γ : P.obj (op E) => classifyFullLevel (X := E) γ) hg).trans hβ))
  have hp := congrArg (fun u : Spec (.of L) ⟶ fullLevelScheme K N => u (closedPoint L)) hm
  rw [show (schemeIso hN (h3 h4) g).hom = _ from schemeIso_mul ..] at hp
  change (diagIso hN (h3 h4) d).hom ((schemeIso hN (h3 h4) (upperUnipotent r)).hom (a (closedPoint L))) = b (closedPoint L) at hp
  exact ((congrArg (diagIso hN (h3 h4) d).hom ((congrArg (schemeIso hN (h3 h4) (upperUnipotent r)).hom ha).trans ((hc r).trans ha.symm))).symm.trans hp)

#print axioms diagonalOrbit_of_unipotent_fixed
end
end IgusaTameComponents
