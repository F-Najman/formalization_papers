import Lemma42NYLLBridge
import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange

/-! # Compatibility of NYLL relative base change with the Mathlib pullback group -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MonObj NeronModelInfra GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open scoped CategoryTheory.MonObj

namespace Lemma42NYLL

noncomputable section

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {A : Scheme.{u}}
  {f : A ⟶ Spec (.of R)} (b : Spec (.of S) ⟶ Spec (.of R))

/-- The canonical Mathlib group structure on the base change, with its underlying
object presented by the same pullback as NYLL. -/
abbrev pullbackGrpObj (G : GrpObj (Over.mk f)) : GrpObj (Over.mk (pullback.snd f b)) :=
  ((Over.pullback b).mapGrp.obj (@Grp.mk _ _ _ (Over.mk f) G)).grp

section Points

variable [GrpObj (Over.mk f)] {T : Scheme.{u}} (t : T ⟶ Spec (.of S))

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackPoint_mul_projection
    (p q : SchemeHomOver t (pullback.snd f b)) :
    let _ := pullbackGrpObj b (inferInstance : GrpObj (Over.mk f))
    baseChangePointToBase b ((relativeGroupLawOfGrpObj S (pullback.snd f b)).mul t p q) =
      (relativeGroupLawOfGrpObj R f).mul (t ≫ b)
        (baseChangePointToBase b p) (baseChangePointToBase b q) := by
  intro _
  let P := Over.mk f
  let x := schemeHomOverToOverHom p
  let y := schemeHomOverToOverHom q
  let x' := schemeHomOverToOverHom (baseChangePointToBase b p)
  let y' := schemeHomOverToOverHom (baseChangePointToBase b q)
  let c := Functor.LaxMonoidal.μ (Over.pullback b) P P
  let m := (Over.pullback b).map μ[P]
  have hμ : m.left ≫ pullback.fst f b = pullback.fst (P ⊗ P).hom b ≫ μ[P].left := by
    exact pullback.lift_fst (pullback.fst (P ⊗ P).hom b ≫ μ[P].left)
      (pullback.snd (P ⊗ P).hom b) _
  have hpair : (lift x y).left ≫ c.left ≫ pullback.fst (P ⊗ P).hom b = (lift x' y').left := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst P P]
      change (lift x y).left ≫ (fst (Over.mk (pullback.snd f b)) (Over.mk (pullback.snd f b))).left ≫
        pullback.fst f b = (lift x' y').left ≫ (fst (Over.mk f) (Over.mk f)).left
      have hl := congrArg Over.Hom.left (lift_fst x y)
      have hr := congrArg Over.Hom.left (lift_fst x' y')
      rw [← Over.comp_left_assoc, hl, ← Over.comp_left, hr]
      rfl
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd P P]
      change (lift x y).left ≫ (snd (Over.mk (pullback.snd f b)) (Over.mk (pullback.snd f b))).left ≫
        pullback.fst f b = (lift x' y').left ≫ (snd (Over.mk f) (Over.mk f)).left
      have hl := congrArg Over.Hom.left (lift_snd x y)
      have hr := congrArg Over.Hom.left (lift_snd x' y')
      rw [← Over.comp_left_assoc, hl, ← Over.comp_left, hr]
      rfl
  apply Subtype.ext
  change (x * y).left ≫ pullback.fst f b = (x' * y').left
  rw [Hom.mul_def, Hom.mul_def]
  change (lift x y ≫ c ≫ m).left ≫ pullback.fst f b = (lift x' y' ≫ μ[P]).left
  simp only [Over.comp_left, Category.assoc, hμ]
  rw [← Category.assoc c.left, ← Category.assoc (lift x y).left, hpair]

end Points

set_option backward.isDefEq.respectTransparency false in
/-- NYLL’s relative base change reconstructs the canonical transported Mathlib
group structure on the same pullback scheme. -/
theorem grpObjOverMk_baseChange (L : RelativeGroupLaw R f) :
    (L.baseChange b).grpObjOverMk = pullbackGrpObj b L.grpObjOverMk := by
  let _ := L.grpObjOverMk
  let L' := L.baseChange b
  let _ := pullbackGrpObj b L.grpObjOverMk
  apply GrpObj.ext
  apply MonObj.ext
  let P := Over.mk (pullback.snd f b)
  let T := P ⊗ P
  let x := overHomEquivSchemeHomOver T P.hom (fst P P)
  let y := overHomEquivSchemeHomOver T P.hom (snd P P)
  apply (overHomEquivSchemeHomOver T P.hom).injective
  refine L'.grpObjOverMk_mul_eq.trans ?_
  change L'.mul T.hom x y = overHomEquivSchemeHomOver T P.hom μ[P]
  have hxy : overHomEquivSchemeHomOver T P.hom μ[P] =
      (relativeGroupLawOfGrpObj S (pullback.snd f b)).mul T.hom x y := by
    rw [MonObj.mul_eq_mul]
    change overHomToSchemeHomOver (fst P P * snd P P) =
      overHomToSchemeHomOver (schemeHomOverToOverHom (overHomToSchemeHomOver (fst P P)) *
        schemeHomOverToOverHom (overHomToSchemeHomOver (snd P P)))
    rw [schemeHomOverToOverHom_overHomToSchemeHomOver,
      schemeHomOverToOverHom_overHomToSchemeHomOver]
  rw [hxy]
  apply (baseChangePointEquiv b (f := f) T.hom).injective
  change baseChangePointToBase b _ = baseChangePointToBase b _
  rw [RelativeGroupLaw.baseChangePointToBase_mul, pullbackPoint_mul_projection,
    relativeGroupLawOfGrpObj_grpObjOverMk_mul]

#print axioms grpObjOverMk_baseChange

end
end Lemma42NYLL
