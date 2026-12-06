import Lemma42ModelNYLL
import Lemma42NYLLBridgeMarking
import Lemma42RelativeModels

/-! # Inheritance of good reduction for a specified Mathlib group-scheme inclusion -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open NeronModelInfra GoodReductionJacobian Lemma42NYLL

namespace Lemma42

noncomputable section

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]

local notation "sη" => Spec.algebraMap R K

omit [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R] in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a smooth proper commutative group scheme with geometrically
connected fibres has good reduction in NYLL's sense, with its identity marking. -/
theorem pointLaw_goodReduction (J : Grp (Over (Spec (.of R)))) [Smooth J.X.hom]
    [IsProper J.X.hom] [GeometricallyConnected J.X.hom] [IsCommMonObj J.X] :
    (pointLaw ((Over.pullback sη).mapGrp.obj J)).HasGoodReduction R K := by
  let L := pointLaw J
  let P := (Over.pullback sη).mapGrp.obj J
  let : GrpObj (Over.mk P.X.hom) := P.grp
  let a : Over.mk (pullback.snd J.X.hom sη) ⟶ Over.mk P.X.hom := 𝟙 _
  let e := overHomToSchemeHomOver a
  refine ⟨J.X.left, J.X.hom, L, e, pointLaw_properties J, pointLaw_commutative J,
    inferInstanceAs (IsIso (𝟙 P.X.left)), ?_⟩
  apply relativeIsHom_baseChange_of_isMonHom sη L a
  change @IsMonHom _ _ _ _ _ (pullbackGrpObj sη L.grpObjOverMk).toMonObj P.grp.toMonObj a
  rw [show L.grpObjOverMk = J.grp from grpObjOverMk_relativeGroupLawOfGrpObj J.grp]
  exact inferInstanceAs (IsMonHom (𝟙 P.X))

set_option backward.isDefEq.respectTransparency false in
/-- A closed inclusion in the generic fibre of a good abelian model produces
an actual marked model of its source over the same Henselian DVR. -/
theorem exists_model_of_generic_subgroup
    (J : Grp (Over (Spec (.of R)))) [Smooth J.X.hom] [IsProper J.X.hom]
    [GeometricallyConnected J.X.hom] [IsCommMonObj J.X]
    (A : Grp (Over (Spec (.of K)))) [Smooth A.X.hom] [IsProper A.X.hom]
    [GeometricallyConnected A.X.hom] [IsCommMonObj A.X]
    (i : A ⟶ (Over.pullback sη).mapGrp.obj J) [IsClosedImmersion i.hom.hom.left] :
    ∃ B : Grp (Over (Spec (.of R))), Smooth B.X.hom ∧ IsProper B.X.hom ∧
      (∀ s : Spec (.of R), _root_.IsConnected (B.X.hom ⁻¹' {s})) ∧
      Nonempty (A ≅ (Over.pullback sη).mapGrp.obj B) := by
  let P := (Over.pullback sη).mapGrp.obj J
  let : GrpObj (Over.mk A.X.hom) := A.grp
  let : GrpObj (Over.mk P.X.hom) := P.grp
  let j : Over.mk A.X.hom ⟶ Over.mk P.X.hom := i.hom.hom
  have : IsMonHom j := inferInstanceAs (IsMonHom i.hom.hom)
  have : IsClosedImmersion (overHomToSchemeHomOver j).val :=
    inferInstanceAs (IsClosedImmersion i.hom.hom.left)
  have : Smooth P.X.hom := inferInstanceAs (Smooth (pullback.snd J.X.hom sη))
  have : IsProper P.X.hom := inferInstanceAs (IsProper (pullback.snd J.X.hom sη))
  have : GeometricallyConnected P.X.hom := inferInstanceAs (GeometricallyConnected (pullback.snd J.X.hom sη))
  have : IsCommMonObj P.X := inferInstanceAs
    (IsCommMonObj ((Over.pullback sη).mapCommGrp.obj (CommGrp.mk J.X)).X)
  have h := RelativeGroupLaw.hasGoodReduction_of_closedAbelianInclusion
    (R := R) (K := K) (pointLaw A) (pointLaw P) (pointLaw_commutative A) (pointLaw_commutative P)
    (pointLaw_properties A) (pointLaw_properties P) (overHomToSchemeHomOver j)
    (relativeIsHom_of_isMonHom j) (pointLaw_goodReduction (R := R) (K := K) J)
  obtain ⟨Y, g, L, e, hY, _, he, hmul⟩ := h
  let B := relativeGroupObject L
  let m := baseChangeGroupIsoOfRelativeIso sη L e hmul
  exact ⟨B, hY.smooth, hY.proper, hY.connectedFibres, ⟨m.symm⟩⟩

end
end Lemma42

#print axioms Lemma42.pointLaw_goodReduction
#print axioms Lemma42.exists_model_of_generic_subgroup
