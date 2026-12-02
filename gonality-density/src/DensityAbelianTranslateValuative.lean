import DensityAbelianTranslateSpecialization
import DensityPicardTranslationBaseChange

/-! # Valuative extension of a translating section in the over category -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti
open scoped Obj

namespace GonalityDensity

universe u

noncomputable section

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

set_option backward.isDefEq.respectTransparency false in
/-- A section on the generic fibre of a proper scheme over a DVR
comes from a unique section of the proper scheme. -/
theorem existsUnique_overSection_extension_over_dvr
    (P : Over (Spec (.of R))) [IsProper P.hom]
    (x : Over.mk (𝟙 (Spec (.of K))) ⟶ (Over.pullback (Spec.algebraMap R K)).obj P) :
    ∃! a : Over.mk (𝟙 (Spec (.of R))) ⟶ P,
      Spec.algebraMap R K ≫ a.left = x.left ≫ pullback.fst P.hom (Spec.algebraMap R K) := by
  let s := Spec.algebraMap R K
  let u := pullback.fst P.hom s
  let y := x.left ≫ u
  have hx : x.left ≫ pullback.snd P.hom s = 𝟙 (Spec (.of K)) := Over.w x
  have hy : y ≫ P.hom = s := by
    change x.left ≫ u ≫ P.hom = _
    rw [show u ≫ P.hom = pullback.snd P.hom s ≫ s from pullback.condition,
      ← Category.assoc, hx]
    exact Category.id_comp _
  obtain ⟨a, ⟨haK, haR⟩, huniq⟩ := existsUnique_section_extension_over_dvr P.hom y hy
  refine ⟨Over.homMk a haR, haK, fun b hb ↦ ?_⟩
  apply Over.OverMorphism.ext
  exact huniq b.left ⟨hb, Over.w b⟩

set_option backward.isDefEq.respectTransparency false in
/-- Translation by a generic section of a proper group scheme is compatible
with projection of every point after the section extends over the DVR. -/
theorem exists_compatible_translation_extension_over_dvr
    (P : Grp (Over (Spec (.of R)))) [IsProper P.X.hom]
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ ((Over.pullback (Spec.algebraMap R K)).mapGrp.obj P).X) :
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ P.X,
      ∀ {B : Over (Spec (.of K))}
        (b : B ⟶ ((Over.pullback (Spec.algebraMap R K)).mapGrp.obj P).X),
        (b ≫ (leftTranslation x).hom).left ≫ pullback.fst P.X.hom (Spec.algebraMap R K) =
          b.left ≫ pullback.fst P.X.hom (Spec.algebraMap R K) ≫ (leftTranslation a).hom.left := by
  obtain ⟨a, ha, _⟩ := existsUnique_overSection_extension_over_dvr P.X x
  exact ⟨a, fun b ↦ baseChangedPoint_comp_leftTranslation_fst (Spec.algebraMap R K) P a b x ha.symm⟩

#print axioms existsUnique_overSection_extension_over_dvr
#print axioms exists_compatible_translation_extension_over_dvr

end
end GonalityDensity
