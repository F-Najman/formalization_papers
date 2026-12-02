import DensityMordellLangQuotientRound4QuotientSheafTests
import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange

/-!
# Base change of the fppf relation quotient
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {B B' : Scheme.{u}} (g : B' ⟶ B) {R X : Over B} (p₁ p₂ : R ⟶ X)

set_option backward.isDefEq.respectTransparency false in
private def quotientPointsBaseChangeEquiv (T : Over B') :
    (quotientPresheaf ((Over.pullback g).map p₂) ((Over.pullback g).map p₁)).obj (op T) ≃
      (quotientPresheaf p₂ p₁).obj (op ((Over.map g).obj T)) := by
  let a := (Over.mapPullbackAdj g).homEquiv T X
  let b := (Over.mapPullbackAdj g).homEquiv T R
  refine {
    toFun := Quot.map a.symm ?_
    invFun := Quot.map a ?_
    left_inv := ?_
    right_inv := ?_ }
  · rintro _ _ ⟨r⟩
    have h₁ := (Over.mapPullbackAdj g).homEquiv_naturality_right_symm r p₁
    have h₂ := (Over.mapPullbackAdj g).homEquiv_naturality_right_symm r p₂
    change a.symm (r ≫ (Over.pullback g).map p₁) = _ at h₁
    change a.symm (r ≫ (Over.pullback g).map p₂) = _ at h₂
    rw [h₁, h₂]
    exact ⟨b.symm r⟩
  · rintro _ _ ⟨r⟩
    have h₁ := (Over.mapPullbackAdj g).homEquiv_naturality_right r p₁
    have h₂ := (Over.mapPullbackAdj g).homEquiv_naturality_right r p₂
    change a (r ≫ p₁) = _ at h₁
    change a (r ≫ p₂) = _ at h₂
    rw [h₁, h₂]
    exact ⟨b r⟩
  · intro y
    induction y using Quot.ind with
    | mk r => exact congrArg (Quot.mk _) (a.apply_symm_apply r)
  · intro y
    induction y using Quot.ind with
    | mk r => exact congrArg (Quot.mk _) (a.symm_apply_apply r)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the presheaf quotient along the base map agrees with the
presheaf quotient of the pulled-back relation. -/
def quotientPresheafBaseChangeIso :
    quotientPresheaf ((Over.pullback g).map p₂) ((Over.pullback g).map p₁) ≅
      (Over.map g).op ⋙ quotientPresheaf p₂ p₁ := by
  refine NatIso.ofComponents (fun T ↦ (quotientPointsBaseChangeEquiv g p₁ p₂ T.unop).toIso) ?_
  intro T U f
  apply ConcreteCategory.hom_ext
  intro x
  induction x using Quot.ind with
  | mk x =>
    exact congrArg (Quot.mk _) ((Over.mapPullbackAdj g).homEquiv_naturality_left_symm f.unop x)

set_option backward.isDefEq.respectTransparency false in
/-- The actual fppf quotient sheaf restricts to the quotient of the base-changed
relation over the new base. -/
def relationQuotientSheafBaseChangeIso :
    schemeRelationQuotientSheaf ((Over.pullback g).map p₁) ((Over.pullback g).map p₂) ≅
      ((Over.map g).sheafPushforwardContinuous (Type (u + 1))
        (Scheme.fppfTopology.over B') (Scheme.fppfTopology.over B)).obj
        (schemeRelationQuotientSheaf p₁ p₂) := by
  let F := (Over.map g).op
  let H := quotientPresheaf p₂ p₁
  let L := uliftFunctor.{u + 1}
  exact (presheafToSheaf _ _).mapIso
      (Functor.isoWhiskerRight (quotientPresheafBaseChangeIso g p₁ p₂) L ≪≫ Functor.associator F H L) ≪≫
    ((Over.map g).pushforwardContinuousSheafificationCompatibility (Type (u + 1))
      (Scheme.fppfTopology.over B') (Scheme.fppfTopology.over B)).app (H ⋙ L)

set_option backward.isDefEq.respectTransparency false in
/-- The base change comparison sends a quotient class to the class of the
adjoint point over the original base. -/
theorem relationQuotientSheafBaseChangeIso_hom_class {T : Over B'}
    (a : T ⟶ (Over.pullback g).obj X) :
    (relationQuotientSheafBaseChangeIso g p₁ p₂).hom.hom.app (op T)
        (relationQuotientClass ((Over.pullback g).map p₁) ((Over.pullback g).map p₂) a) =
      relationQuotientClass p₁ p₂ ((Over.mapPullbackAdj g).homEquiv T X |>.symm a) := by
  let J := Scheme.fppfTopology.over B'
  let K := Scheme.fppfTopology.over B
  let F := Over.map g
  let H := quotientPresheaf p₂ p₁
  let L := uliftFunctor.{u + 1}
  let I := Functor.isoWhiskerRight (quotientPresheafBaseChangeIso g p₁ p₂) L ≪≫
    Functor.associator F.op H L
  let b : (quotientPresheaf ((Over.pullback g).map p₂) ((Over.pullback g).map p₁) ⋙ L).obj
      (op T) := ULift.up (Quot.mk _ a)
  have h : toSheafify J _ ≫ (relationQuotientSheafBaseChangeIso g p₁ p₂).hom.hom =
      I.hom ≫ Functor.whiskerLeft F.op (toSheafify K (H ⋙ L)) := by
    change toSheafify J _ ≫ sheafifyMap J I.hom ≫
      ((F.pushforwardContinuousSheafificationCompatibility (Type (u + 1)) J K).hom.app (H ⋙ L)).hom = _
    exact Functor.toSheafify_comp_sheafifyMap_comp_sheafificationCompatibility_hom
      F (Type (u + 1)) J K I.hom
  have hb : I.hom.app (op T) b = ULift.up (Quot.mk _
      ((Over.mapPullbackAdj g).homEquiv T X |>.symm a)) := rfl
  rw [relationQuotientClass, relationQuotientClass, quotientSheaf.π_hom, quotientSheaf.π_hom]
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op T)) b
  simp only [NatTrans.comp_app, types_comp_apply] at h' ⊢
  rw [hb] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
/-- Representing the base-changed quotient represents the restriction of the
original quotient, which carries its canonical descent datum. -/
def relationQuotientRestrictionRepresentableBy {Y : Over B'}
    (r : (relationQuotientPresheaf ((Over.pullback g).map p₁)
      ((Over.pullback g).map p₂)).RepresentableBy Y) :
    ((Over.map g).op ⋙ relationQuotientPresheaf p₁ p₂).RepresentableBy Y :=
  r.ofIso ((sheafToPresheaf _ _).mapIso (relationQuotientSheafBaseChangeIso g p₁ p₂))

#print axioms quotientPresheafBaseChangeIso
#print axioms relationQuotientSheafBaseChangeIso
#print axioms relationQuotientSheafBaseChangeIso_hom_class
#print axioms relationQuotientRestrictionRepresentableBy

end
end GonalityDensity
