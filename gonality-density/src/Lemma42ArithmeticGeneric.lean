import Lemma42DegreePoint
import DensityAbelTranslateCurveIso
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange

/-! # The prescribed generic inclusion and arbitrary Picard point under scalar extension -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]


section Generic

variable {C : Scheme.{u}} (p : C ⟶ Spec (.of K))
  [IsProper p] [RelativeDimensionLE 1 p] [SmoothOfRelativeDimension 1 p]
  [GeometricallyConnected p] [HasPicardScheme p] [HasPicardComponent p 0]
  [IsClosedImmersion (picardComponentι p 0).left]
  {X : Over (Spec (.of L))} [IsProper X.hom] [RelativeDimensionLE 1 X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
  [HasPicardScheme X.hom] [HasPicardComponent X.hom 0]
  [IsOpenImmersion (picardComponentι X.hom 0).left]
  [IsClosedImmersion (picardComponentι X.hom 0).left]
  {d : ℕ} [HasPicardComponent X.hom (d : ℤ)]
  [IsClosedImmersion (picardComponentι X.hom (d : ℤ)).left]
  {H : Over (Spec (.of K))} {H' : Over (Spec (.of L))}
  (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)
  (r' : (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor.RepresentableBy H')

local instance baseCurveProper : IsProper (Over.mk (pullback.fst (Spec.algebraMap K L) p)).hom :=
  inferInstanceAs (IsProper (pullback.fst (Spec.algebraMap K L) p))

local instance baseCurveDim : RelativeDimensionLE 1 (Over.mk (pullback.fst (Spec.algebraMap K L) p)).hom :=
  inferInstanceAs (RelativeDimensionLE 1 (pullback.fst (Spec.algebraMap K L) p))

local instance baseCurvePicard : HasPicardScheme (Over.mk (pullback.fst (Spec.algebraMap K L) p)).hom :=
  (picardSchemeBaseChangeRepresentableBy p (Spec.algebraMap K L)).isRepresentable

variable (e : X ≅ Over.mk (pullback.fst (Spec.algebraMap K L) p))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The transported inclusion and the degree-d point carry exact marks in the full
Picard scheme. The original point can be specified in any degree of the full scheme. -/
theorem exists_transport_generic_marked_translate
    (A : AbelianVariety K) (j : Grp.mk A.toOver ⟶ Grp.mk (picardComponent p 0))
    [IsClosedImmersion j.hom.hom.left] (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardScheme p)
    (h : Set.range ((j.hom.hom ≫ picardComponentι p 0) ≫ (leftTranslation x).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism p r).left) :
    let picardBase := picardSchemeBaseChangeIso p (Spec.algebraMap K L)
    let P := picardSchemeSourceIso e
    ∃ (j' : Grp.mk (A.baseChange L).toOver ⟶ Grp.mk (picardComponent X.hom 0))
      (x' : 𝟙_ (Over (Spec (.of L))) ⟶ picardComponent X.hom (d : ℤ)),
      IsClosedImmersion j'.hom.hom.left ∧
      j'.hom.hom ≫ picardComponentι X.hom 0 =
        (Over.pullback (Spec.algebraMap K L)).map (j.hom.hom ≫ picardComponentι p 0) ≫ picardBase.inv ≫ P.hom ∧
      x' ≫ picardComponentι X.hom (d : ℤ) =
        Functor.LaxMonoidal.ε (Over.pullback (Spec.algebraMap K L)) ≫ (Over.pullback (Spec.algebraMap K L)).map x ≫ picardBase.inv ≫ P.hom ∧
      Set.range ((j'.hom.hom ≫ picardComponentι X.hom 0) ≫
        (leftTranslation (x' ≫ picardComponentι X.hom (d : ℤ))).hom).left ⊆
        Set.range (effectiveDivisorAbelMorphism X.hom r').left := by
  let F := Over.pullback (Spec.algebraMap K L)
  let picardBase := picardSchemeBaseChangeIso p (Spec.algebraMap K L)
  let P := picardSchemeSourceIso e
  let i : A.toOver ⟶ picardScheme p := j.hom.hom ≫ picardComponentι p 0
  let a := Functor.LaxMonoidal.ε F ≫ F.map x ≫ picardBase.inv ≫ P.hom
  let b : (A.baseChange L).toOver ⟶ picardScheme X.hom := F.map i ≫ picardBase.inv ≫ P.hom
  let : GrpObj (F.obj (picardScheme p)) := Functor.grpObjObj
  let : GrpObj (F.obj A.toOver) := Functor.grpObjObj
  have : IsMonHom i := inferInstanceAs (IsMonHom (j.hom.hom ≫ picardComponentι p 0))
  have : IsMonHom (M := (A.baseChange L).toOver) (F.map i) := inferInstanceAs
    (IsMonHom (F.mapGrp.map (Grp.ofHom i)).hom.hom)
  have : IsMonHom picardBase.inv := isMonHom_picardSchemeBaseChangeIso_inv p (Spec.algebraMap K L)
  have : IsMonHom P.hom := isMonHom_picardSchemeSourceIso_hom e
  have : IsMonHom b := inferInstanceAs (IsMonHom (F.map i ≫ picardBase.inv ≫ P.hom))
  have : IsClosedImmersion i.left := inferInstanceAs
    (IsClosedImmersion (j.hom.hom.left ≫ (picardComponentι p 0).left))
  have : IsClosedImmersion (F.map i).left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left _ i).flip inferInstance
  have : IsIso picardBase.inv.left := (Over.forget _).map_isIso picardBase.inv
  have : IsIso P.hom.left := (Over.forget _).map_isIso P.hom
  have : IsClosedImmersion b.left := inferInstanceAs
    (IsClosedImmersion ((F.map i).left ≫ picardBase.inv.left ≫ P.hom.left))
  have : ConnectedSpace (A.baseChange L).toOver.left :=
    GeometricallyConnected.connectedSpace _ (A.baseChange L).toOver.hom.isOpenMap
  obtain ⟨j', hj', hjm, hjc⟩ := exists_lift_connected_closedSubgroup
    (A := (A.baseChange L).toOver) b (picardComponentι X.hom 0)
  have h' : Set.range (b ≫ (leftTranslation a).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism X.hom r').left :=
    range_translated_transport_subset_abel p (Spec.algebraMap K L) r e r' i x h
  obtain ⟨x', hx'⟩ := exists_degree_point_of_translate_in_abel X.hom r'
    (Grp.mk (A.baseChange L).toOver) b a h'
  refine ⟨Grp.ofHom j', x', hjc, hj', hx', ?_⟩
  change Set.range ((j' ≫ picardComponentι X.hom 0) ≫
    (leftTranslation (x' ≫ picardComponentι X.hom (d : ℤ))).hom).left ⊆ _
  rw [hj', hx']
  exact h'

end Generic

end
end Lemma42

#print axioms Lemma42.exists_transport_generic_marked_translate
