import ModularGeometricJClassification
import TatePuncturedModularCover

/-!
# Geometric points of the actual marked elliptic cover
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom ModuliProblem

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N] (E : EllObj (levelInvertBase N))

private abbrev cover := naiveLevelCover N E
private abbrev torsionPoint := E.curve.torsionPointHom N
private abbrev Y := levelFamily N (levelInvertBase N)

private def markingSection {S : Over E.base} (a : S ⟶ cover N E) :
    𝟙_ (Over (E.baseChangeFunctor.obj S).base) ⟶
      Over.mk (E.baseChangeFunctor.obj S).curve.structureMap :=
  naiveLocusHom (torsionPoint N E) a (.ofAdd 1)

private theorem markingSection_surj {S : Over E.base}
    (P : 𝟙_ (Over (E.baseChangeFunctor.obj S).base) ⟶
      Over.mk (E.baseChangeFunctor.obj S).curve.structureMap)
    (hP : (E.baseChangeFunctor.obj S).curve.IsOfNaiveExactOrder P N) :
    ∃ a : S ⟶ cover N E, markingSection N E a = P := by
  let H := E.baseChangeFunctor.obj S
  let φ := (zmodMonoidHomEquiv N _).symm ⟨P, hP.pow_eq_one⟩
  have hφ : φ (.ofAdd 1) = P := zmodMonoidHomEquiv_symm_apply_ofAdd_one _
  have hφ' : H.curve.IsFiberwiseInjective φ :=
    isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (hφ.symm ▸ hP)
  let α := (naiveLevelEquiv H).symm ⟨φ, hφ'⟩
  let e := naiveLocusEquiv (X := E) (torsionPoint N E)
    (fun _ psi ↦ E.curve.existsUnique_comp_torsionPointHom N psi) S
  obtain ⟨a, ha⟩ := e.surjective α
  refine ⟨a, ?_⟩
  change naiveLocusHom (torsionPoint N E) a (.ofAdd 1) = P
  have h := congrArg (fun x ↦ (naiveLevelEquiv H x).val (.ofAdd 1)) ha
  rwa [naiveLevelEquiv_naiveLocusEquiv, Equiv.apply_symm_apply, hφ] at h

private theorem markingSection_comp {S T : Over E.base}
    (a : S ⟶ T) (b : T ⟶ cover N E) :
    let g := E.baseChangeFunctor.map a
    markingSection N E (a ≫ b) =
      pointsPullback g.isPullback g.zero_total (markingSection N E b) := by
  apply (E.baseChangePointsEquiv S).injective
  rw [EllObj.baseChangePointsEquiv_pointsPullback]
  simp only [markingSection, baseChangePointsEquiv_naiveLocusHom, Category.assoc]

private theorem pullbackPoint_comp {B : Scheme} {X Y Z : EllObj B} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap) :
    pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total P =
      pointsPullback f.isPullback f.zero_total (pointsPullback g.isPullback g.zero_total P) :=
  pointsPullback_comp g.isPullback g.zero_total f.isPullback f.zero_total P

private def universalCoverMarking (hN : 4 ≤ N) : E.baseChangeFunctor.obj (cover N E) ⟶ Y N :=
  (EllObj.existsUnique_hom_yOne hN (E.isOfNaiveExactOrder_naiveExactOrderPoint N)).exists.choose

private theorem classifyCoverMarking {S : Over E.base} (a : S ⟶ cover N E) (hN : 4 ≤ N) :
    let g := E.baseChangeFunctor.map a ≫ universalCoverMarking N E hN
    pointsPullback g.isPullback g.zero_total EllObj.yOnePoint = markingSection N E a := by
  let c := universalCoverMarking N E hN
  have hc := (EllObj.existsUnique_hom_yOne hN (E.isOfNaiveExactOrder_naiveExactOrderPoint N)).exists.choose_spec
  change pointsPullback (c ≫ EllObj.yOneι _ _).isPullback (c ≫ EllObj.yOneι _ _).zero_total
    (EllObj.universalTatePoint _) = _ at hc
  rw [pullbackPoint_comp] at hc
  change pointsPullback c.isPullback c.zero_total EllObj.yOnePoint =
    markingSection N E (𝟙 (cover N E)) at hc
  let g := E.baseChangeFunctor.map a ≫ c
  change pointsPullback g.isPullback g.zero_total EllObj.yOnePoint = markingSection N E a
  dsimp only [g]
  rw [pullbackPoint_comp, hc, ← markingSection_comp, Category.comp_id]

private theorem classifying_base {S : Over E.base} (a : S ⟶ cover N E) (hN : 4 ≤ N) :
    (E.baseChangeFunctor.map a ≫ universalCoverMarking N E hN).base =
      a.left ≫ naiveLevelCoverToModularPullback N E hN ≫ pullback.fst _ _ := by
  have h : naiveLevelCoverToModularPullback N E hN ≫ pullback.fst _ _ =
      (universalCoverMarking N E hN).base := by
    unfold naiveLevelCoverToModularPullback
    exact pullback.lift_fst _ _ _
  rw [h]
  rfl

private theorem classifying_snd (hN : 4 ≤ N) :
    naiveLevelCoverToModularPullback N E hN ≫ pullback.snd _ _ = (cover N E).hom := by
  unfold naiveLevelCoverToModularPullback
  exact pullback.lift_snd _ _ _

private theorem yOne_arrow_unique {X : EllObj (levelInvertBase N)}
    {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap} (hN : 4 ≤ N)
    (hP : X.curve.IsOfNaiveExactOrder P N) (c d : X ⟶ Y N)
    (hc : pointsPullback c.isPullback c.zero_total EllObj.yOnePoint = P)
    (hd : pointsPullback d.isPullback d.zero_total EllObj.yOnePoint = P) : c = d := by
  apply (EllObj.existsUnique_hom_yOne hN hP).unique
  · rw [pullbackPoint_comp]
    exact hc
  · rw [pullbackPoint_comp]
    exact hd

set_option backward.isDefEq.respectTransparency false in
/-- Every geometric point of the pullback of the affine modular j-map along an elliptic
family lifts to the scheme of its exact-order markings. -/
theorem modularPullback_geometric_lifts_to_marking (hN : 4 ≤ N)
    {R : Type} [Field R] [IsAlgClosed R]
    (f : Spec (.of R) ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N E)) :
    ∃ a : Spec (.of R) ⟶ (cover N E).left,
      a ≫ naiveLevelCoverToModularPullback N E hN = f := by
  let a := f ≫ pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let u := f ≫ pullback.fst (primeToLevelModularJMap N) (ellipticFamilyJMap N E)
  let T := Over.mk a
  let X := E.baseChangeFunctor.obj T
  let V := (Y N).baseChangeFunctor.obj (Over.mk u)
  let k := E.baseChangeFunctorHom T
  let b := (Y N).baseChangeFunctorHom (Over.mk u)
  have hu : u ≫ primeToLevelModularJMap N = a ≫ ellipticFamilyJMap N E := by
    simp only [u, a, Category.assoc, pullback.condition]
  obtain ⟨hb, hj⟩ := (ellipticFamilyJMap_pullback_iff N E u a).mp hu
  have hkJ := appTop_j_of_isPullback k.isPullback k.zero_total
  have hbJ := appTop_j_of_isPullback b.isPullback b.zero_total
  change a.appTop E.curve.j = X.curve.j at hkJ
  change u.appTop (Y N).curve.j = V.curve.j at hbJ
  have hJV : V.curve.j = X.curve.j := hbJ.symm.trans (hj.trans hkJ)
  obtain ⟨e, ho, hz⟩ := exists_pointedEllipticIso_of_j_eq_algClosed V.curve X.curve hJV
  let i : X ⟶ V :=
    { base := 𝟙 _
      base_structureMap := by
        change (𝟙 (Spec (.of R))) ≫ (u ≫ levelStructure N (levelInvertBase N)) = a ≫ E.structureMap
        exact (Category.id_comp _).trans hb
      total := e.hom
      isPullback := IsPullback.of_horiz_isIso ⟨by simpa using ho⟩
      zero_total := by simpa using hz }
  let g := i ≫ b
  let P := pointsPullback g.isPullback g.zero_total EllObj.yOnePoint
  have hP : X.curve.IsOfNaiveExactOrder P N :=
    EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback g.isPullback g.zero_total
  obtain ⟨m, hm⟩ := markingSection_surj N E P hP
  have hm' := classifyCoverMarking N E m hN
  let c := E.baseChangeFunctor.map m ≫ universalCoverMarking N E hN
  have hc : pointsPullback c.isPullback c.zero_total EllObj.yOnePoint = P := hm'.trans hm
  have heq : c = g := yOne_arrow_unique N hN hP c g hc rfl
  have hg : g.base = u := by
    change 𝟙 _ ≫ u = u
    exact Category.id_comp _
  refine ⟨m.left, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, ← classifying_base N E m hN]
    exact (congrArg EllObj.Hom.base heq).trans hg
  · rw [Category.assoc, classifying_snd]
    exact Over.w m

#print axioms modularPullback_geometric_lifts_to_marking

end
end NajmanSupersingular.YOneModel
