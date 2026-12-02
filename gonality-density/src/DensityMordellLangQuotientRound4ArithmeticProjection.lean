import DensityMordellLangQuotientRound4EffectiveDescent
import DensityMordellLangQuotientRound4ProperQuotient
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# Descent of the canonical abelian coset projection
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {B B' : Scheme.{u}} (g : B' ⟶ B) {R X P : Over B} {P' : Over B'}
  (p₁ p₂ : R ⟶ X) (r : (relationQuotientPresheaf p₁ p₂).RepresentableBy P)
  (r' : (relationQuotientPresheaf ((Over.pullback g).map p₁)
    ((Over.pullback g).map p₂)).RepresentableBy P')

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Base changing the canonical quotient projection gives the canonical
projection for the base-changed relation, through the representing isomorphism. -/
theorem exists_relationQuotientProjection_baseChangeIso :
    ∃ e : (Over.pullback g).obj P ≅ P',
      ((Over.pullback g).map (relationQuotientProjection p₁ p₂ r)) ≫ e.hom =
        relationQuotientProjection ((Over.pullback g).map p₁) ((Over.pullback g).map p₂) r' := by
  let F := Over.pullback g
  let adj := Over.mapPullbackAdj g
  let a := adj.representableByComp r
  let b := relationQuotientRestrictionRepresentableBy g p₁ p₂ r'
  let q := relationQuotientProjection p₁ p₂ r
  let q' := relationQuotientProjection (F.map p₁) (F.map p₂) r'
  let e := a.uniqueUpToIso b
  have h₁ : b.homEquiv q' = a.homEquiv (F.map q) := by
    change (relationQuotientSheafBaseChangeIso g p₁ p₂).hom.hom.app (op (F.obj X)) (r'.homEquiv q') =
      r.homEquiv ((adj.homEquiv (F.obj X) P).symm (F.map q))
    rw [show r'.homEquiv q' = relationQuotientClass (F.map p₁) (F.map p₂) (𝟙 (F.obj X)) by
      exact r'.homEquiv.apply_symm_apply _]
    rw [relationQuotientSheafBaseChangeIso_hom_class]
    have h₂ := adj.homEquiv_naturality_right_symm (𝟙 (F.obj X)) q
    rw [Category.id_comp] at h₂
    rw [h₂, relationQuotientProjection_homEquiv]
  refine ⟨e, b.homEquiv.injective ?_⟩
  rw [h₁]
  have he : e.hom = b.homEquiv.symm (a.homEquiv (𝟙 (F.obj P))) := rfl
  rw [he, Functor.RepresentableBy.comp_homEquiv_symm, ← a.homEquiv_comp, Category.comp_id,
    Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- An fpqc-local property of the canonical projection can be checked on
the canonical projection for the base-changed equivalence relation. -/
theorem relationQuotientProjection_mem_of_baseChange [Surjective g] [Flat g] [QuasiCompact g]
    (M : MorphismProperty Scheme.{u}) [M.RespectsIso]
    [M.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (h : M (relationQuotientProjection ((Over.pullback g).map p₁)
      ((Over.pullback g).map p₂) r').left) : M (relationQuotientProjection p₁ p₂ r).left := by
  obtain ⟨e, he⟩ := exists_relationQuotientProjection_baseChangeIso g p₁ p₂ r r'
  let q := relationQuotientProjection p₁ p₂ r
  have hIso : IsIso e.hom.left := (Over.forget B').map_isIso e.hom
  have hM : M ((Over.pullback g).map q).left := by
    apply (M.cancel_right_of_respectsIso _ e.hom.left).mp
    have he' := congrArg (fun f ↦ Over.Hom.left f) he
    rw [Over.comp_left] at he'
    exact he' ▸ h
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := M)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (Over.isPullback_pullback_map_left g q)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hM

#print axioms exists_relationQuotientProjection_baseChangeIso
#print axioms relationQuotientProjection_mem_of_baseChange

end
end GonalityDensity
