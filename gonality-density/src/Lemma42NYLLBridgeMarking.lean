import Lemma42NYLLBridgeBaseChange

/-! # The prescribed relative generic isomorphism as an isomorphism of group schemes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory NeronModelInfra GoodReductionJacobian

namespace Lemma42NYLL

noncomputable section

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {A B : Scheme.{u}}
  {f : A ⟶ Spec (.of R)} {g : B ⟶ Spec (.of S)} (b : Spec (.of S) ⟶ Spec (.of R))
  [GrpObj (Over.mk g)]

/-- The actual group scheme represented by a NYLL relative group law. -/
abbrev relativeGroupObject (L : RelativeGroupLaw R f) : Grp (Over (Spec (.of R))) :=
  @Grp.mk _ _ _ (Over.mk f) L.grpObjOverMk

set_option backward.isDefEq.respectTransparency false in
/-- A relative base-change homomorphism is a Mathlib group homomorphism on the
same pullback, without changing its underlying scheme map. -/
theorem isMonHom_of_relativeIsHom_baseChange (L : RelativeGroupLaw R f)
    (i : SchemeHomOver (pullback.snd f b) g)
    (hi : (L.baseChange b).IsHom (relativeGroupLawOfGrpObj S g) i) :
    let _ := pullbackGrpObj b L.grpObjOverMk
    IsMonHom (schemeHomOverToOverHom i) := by
  intro _
  change @IsMonHom _ _ _ _ _ (pullbackGrpObj b L.grpObjOverMk).toMonObj
    (inferInstance : GrpObj (Over.mk g)).toMonObj (schemeHomOverToOverHom i)
  rw [← grpObjOverMk_baseChange b L,
    ← grpObjOverMk_relativeGroupLawOfGrpObj (inferInstance : GrpObj (Over.mk g))]
  exact isMonHom_of_relativeIsHom (L.baseChange b) (relativeGroupLawOfGrpObj S g) i hi

set_option backward.isDefEq.respectTransparency false in
/-- The canonical pullback of a represented group homomorphism preserves the
relative group operations on test schemes. -/
theorem relativeIsHom_baseChange_of_isMonHom (L : RelativeGroupLaw R f)
    (i : Over.mk (pullback.snd f b) ⟶ Over.mk g)
    (hi : let _ := pullbackGrpObj b L.grpObjOverMk; IsMonHom i) :
    (L.baseChange b).IsHom (relativeGroupLawOfGrpObj S g) (overHomToSchemeHomOver i) := by
  let _ := (L.baseChange b).grpObjOverMk
  have h : IsMonHom i := by
    change @IsMonHom _ _ _ _ _ (L.baseChange b).grpObjOverMk.toMonObj
      (inferInstance : GrpObj (Over.mk g)).toMonObj i
    rw [grpObjOverMk_baseChange b L]
    exact hi
  intro T t x y
  have h' := relativeIsHom_of_isMonHom i t x y
  rw [relativeGroupLawOfGrpObj_grpObjOverMk_mul (L.baseChange b) t x y] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
/-- A specified isomorphism from a NYLL base-changed group is the same
isomorphism of Mathlib group schemes, including on the generic fibre. -/
def baseChangeGroupIsoOfRelativeIso (L : RelativeGroupLaw R f)
    (e : SchemeHomOver (pullback.snd f b) g) [IsIso e.1]
    (he : (L.baseChange b).IsHom (relativeGroupLawOfGrpObj S g) e) :
    (Over.pullback b).mapGrp.obj (relativeGroupObject L) ≅ Grp.mk (Over.mk g) := by
  let _ := pullbackGrpObj b L.grpObjOverMk
  let E : Over.mk (pullback.snd f b) ≅ Over.mk g := Over.isoMk (asIso e.1) e.2
  have _ : IsMonHom E.hom := isMonHom_of_relativeIsHom_baseChange b L e he
  exact Grp.mkIso' E

/-- The group isomorphism retains the given scheme morphism as its marking. -/
theorem baseChangeGroupIsoOfRelativeIso_hom_left (L : RelativeGroupLaw R f)
    (e : SchemeHomOver (pullback.snd f b) g) [IsIso e.1]
    (he : (L.baseChange b).IsHom (relativeGroupLawOfGrpObj S g) e) :
    (baseChangeGroupIsoOfRelativeIso b L e he).hom.hom.hom.left = e.1 :=
  rfl

#print axioms isMonHom_of_relativeIsHom_baseChange
#print axioms relativeIsHom_baseChange_of_isMonHom
#print axioms baseChangeGroupIsoOfRelativeIso
#print axioms baseChangeGroupIsoOfRelativeIso_hom_left

end
end Lemma42NYLL
