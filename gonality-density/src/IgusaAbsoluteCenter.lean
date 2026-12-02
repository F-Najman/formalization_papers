import IgusaComponentTower
import IgusaComponentTransport
import IgusaComponentPlaceAdapter

/-! # The place above a supersingular point for the absolute primitive cover -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaDifferentPlace IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaFullLevelUniversal IgusaPrincipalMass
namespace IgusaAbsoluteCenter
noncomputable section
universe u

/-- A DVR center of a totally ramified function-field place over a specified modular point. -/
def HasCenter {K : Type u} [Field K] {X S T : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (f : X ⟶ S) [IsDominant f] (i : S ⟶ T) (m : S ⟶ Spec (.of K)) (y : T) : Prop :=
  let _ : S.Over (Spec (.of K)) := ⟨m⟩
  let _ : X.Over (Spec (.of K)) := ⟨f ≫ m⟩
  let _ := f.functionFieldMap.hom.toAlgebra
  ∃ (z : X) (_ : IsDiscreteValuationRing (X.presheaf.stalk z)),
    i (f z) = y ∧ (X.toPlace (k := K) z).IsTotallyRamified S.functionField

private theorem fromLocal {K : Type u} [Field K] {X S T : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (f : X ⟶ S) [IsDominant f] (i : S ⟶ T) (m : S ⟶ Spec (.of K))
    {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [IsAlgClosed (ResidueField A)]
    (g : Spec (.of A) ⟶ S) [IsDominant g] [IsPreimmersion g]
    (j : Spec (.of B) ⟶ X) [IsDominant j] [IsPreimmersion j]
    (h : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)
    (y : T) (hc : i (f (j (closedPoint B))) = y) : HasCenter f i m y := by
  let _ : S.Over (Spec (.of K)) := ⟨m⟩
  let _ : X.Over (Spec (.of K)) := ⟨f ≫ m⟩
  let _ : f.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ := stalk_isDiscreteValuationRing_of_localModel j
  exact ⟨j (closedPoint B), inferInstance, hc, isTotallyRamified_toPlace_of_localModel f g j K h⟩

private theorem fromFamily {K : Type u} [Field K] {S T : Scheme.{u}} [IsIntegral S]
    (i : S ⟶ T) (m : S ⟶ Spec (.of K))
    {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAlgClosed (ResidueField A)]
    {g : Spec (.of A) ⟶ S} [IsDominant g] [QuasiCompact g] [IsPreimmersion g]
    {F : EllipticCurveGeom S} {E : EllipticCurveGeom (Spec (.of A))} (Q : FamilyPullback E F g)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    [IsIntegral (primitiveIdeal F p hS n).subscheme] [IsDominant (structureMap F p hS n)]
    (y : T) (hy : i (g (closedPoint A)) = y)
    (hd : let B := IgusaChartAction.residualSections (E := E) p (Scheme.natCast_eq_zero_of_hom g hS) n
      ∃ (_ : IsDomain B), IsDiscreteValuationRing B) :
    HasCenter (structureMap F p hS n) i m y := by
  let hA := Scheme.natCast_eq_zero_of_hom g hS
  let B := IgusaChartAction.residualSections (E := E) p hA n
  let t := structureMap E p hA n
  let _ := affineAlgebra t
  obtain ⟨db,vb⟩ := hd
  let _ : IsDomain B := db
  let _ : IsDiscreteValuationRing B := vb
  obtain ⟨hf,hflat⟩ := finite_flat E p hA n
  let _ : Module.Finite A B := affineAlgebra_finite t
  let _ : Module.Flat A B := affineAlgebra_flat t
  exact fromLocal (structureMap F p hS n) i m g (IgusaBranchProjection.fromRing Q p hS n)
    (IgusaBranchProjection.cartesian Q p hS n).w y ((congrArg i (IgusaBranchProjection.center Q p hS n)).trans hy)

variable (K : Type u) [Field K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (p : ℕ) [Fact p.Prime] [CharP K p]

private abbrev familyOn (U : (fullLevelScheme K N).Opens) :=
  (universalFamily K N hN hlevel).baseChangeFunctor.obj (Over.mk U.ι)

private abbrev charOn (U : (fullLevelScheme K N).Opens) : (p : Γ(U.toScheme, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom (familyOn K N hN hlevel U).structureMap
    (Scheme.natCast_spec_eq_zero (p := p) (.of K))

/-- The absolute place assertion depends on the open component and the point above which
it is centered. It tolerates changing the marked point used to describe that open. -/
def OnOpen (U : (fullLevelScheme K N).Opens) (y : fullLevelScheme K N) (n : ℕ) : Prop :=
  let E := (familyOn K N hN hlevel U).curve
  let h := charOn K N hN hlevel p U
  ∀ (iS : IsIntegral U.toScheme) (iX : IsIntegral (primitiveIdeal E p h n).subscheme)
    (hf : IsDominant (structureMap E p h n)),
    @HasCenter K _ _ U.toScheme _ iX iS (structureMap E p h n) hf U.ι
      (U.ι ≫ (fullLevelSchemeOver K N hN hlevel).hom) y

variable [IsAlgClosed K] (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

include hN hlevel in
private theorem stalkClosedResidue :
    let s := classifyFullLevel β
    let x := s (closedPoint K)
    IsAlgClosed (ResidueField ((fullLevelScheme K N).presheaf.stalk x)) := by
  exact IsAlgClosed.of_ringEquiv K _
    (residueFieldRingEquivOfSection (classifyFullLevel_comp_structure hN hlevel β)).symm

include hss in
/-- The absolute finite cover has a totally ramified function-field place over its mark. -/
theorem own_center (n : ℕ) :
    let y := classifyFullLevel β (closedPoint K)
    OnOpen K N hN hlevel p (componentOpen K N hN hlevel y) y n := by
  let y := classifyFullLevel β (closedPoint K)
  let U := componentOpen K N hN hlevel y
  let S := component K N hN hlevel y
  let A₀ := IgusaComponentBranch.stalkBase K N y
  let A : Type u := A₀
  let aRing : CommRing A := @CommRingCat.instCommRingObjForgetRingHomCarrier A₀
  let _ : CommRing A := aRing
  let g : Spec (.of A) ⟶ S := IgusaComponentBranch.localMap K N hN hlevel y
  let F : EllipticCurveGeom S := (componentFamily K N hN hlevel y).curve
  let E := F.baseChange g
  let Q : FamilyPullback E F g := FamilyPullback.canonical F g
  let i := componentInclusion K N hN hlevel y
  let m := i ≫ (fullLevelSchemeOver K N hN hlevel).hom
  let hS := componentChar K N hN hlevel y p
  let hg := IgusaComponentBranch.localMap_dominant K N hN hlevel y
  let hqc := IgusaComponentBranch.localMap_qc K N hN hlevel y
  let hi := IgusaComponentBranch.localMap_preimmersion K N hN hlevel y
  obtain ⟨da,va⟩ := IgusaHasseLocal.fullLevelStalk_isDiscreteValuationRing hN hlevel (classifyFullLevel β)
    (classifyFullLevel_comp_structure hN hlevel β)
  have he : g ≫ i = (fullLevelScheme K N).fromSpecStalk y := Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  have hy : i (g (closedPoint A)) = y := (congrArg (fun t => t (closedPoint A)) he).trans Scheme.fromSpecStalk_closedPoint
  obtain ⟨db,vb,_⟩ := IgusaComponentBranch.unique_branch K N hN hlevel p V hss β n
  unfold OnOpen
  dsimp only
  intro iS iX hf
  have result := @fromFamily K _ S _ iS i m A aRing da va
    (stalkClosedResidue K N hN hlevel V β) g hg hqc hi F E Q p _ hS n iX hf y hy ⟨db,vb⟩
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `result)

include hss in
/-- Total ramification over every marked supersingular point lying on a fixed component. -/
theorem center (x : fullLevelScheme K N)
    (hy : classifyFullLevel β (closedPoint K) ∈ componentOpen K N hN hlevel x) (n : ℕ) :
    OnOpen K N hN hlevel p (componentOpen K N hN hlevel x) (classifyFullLevel β (closedPoint K)) n := by
  rw [componentOpen_eq_of_mem K N hN hlevel hy]
  exact own_center K N hN hlevel p V hss β n

end
end IgusaAbsoluteCenter
