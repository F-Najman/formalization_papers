import DensityAbelianTranslateFromAbelPoint
import DensityPicardGroupBaseChange

/-! # The translation on the specified special fibre in Lemma 4.2 -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {S U : Scheme.{u}} (s : U ⟶ S)

/-- Restrict a section to any fibre, including the generic and residue fibres. -/
def fibreSection {P : Over S} (a : 𝟙_ (Over S) ⟶ P) :
    𝟙_ (Over U) ⟶ (Over.pullback s).obj P :=
  Over.homMk (pullback.lift (s ≫ a.left) (𝟙 U) (by
    simp only [Category.assoc, Over.w, Over.tensorUnit_hom, Category.comp_id]
    exact (Category.id_comp s).symm))
    (pullback.lift_snd _ _ _)

@[simp, reassoc]
theorem fibreSection_fst {P : Over S} (a : 𝟙_ (Over S) ⟶ P) :
    (fibreSection s a).left ≫ pullback.fst P.hom s = s ≫ a.left :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a translated morphism translates the pullback of the
original morphism by the restriction of the same section. -/
theorem pullback_translate (P : Grp (Over S)) {T : Over S} (b : T ⟶ P.X)
    (a : 𝟙_ (Over S) ⟶ P.X) :
    (Over.pullback s).map (b ≫ (leftTranslation a).hom) =
      (Over.pullback s).map b ≫
        (leftTranslation (G := ((Over.pullback s).mapGrp.obj P).X) (fibreSection s a)).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [(Over.isPullback_pullback_map_left s _).w,
      baseChangedPoint_comp_leftTranslation_fst s P a _ _ (fibreSection_fst s a),
      (Over.isPullback_pullback_map_left s b).w_assoc, Over.comp_left]
  · exact (Over.w _).trans (Over.w _).symm

variable {X : Scheme.{u}} (f : X ⟶ S) [HasPicardScheme f]

set_option backward.isDefEq.respectTransparency false in
/-- In the Picard scheme of the fibre the specialized map is literally addition
of the specialized point and the specialized original morphism. -/
theorem specialize_translate {T : Over S} (b : T ⟶ picardScheme f)
    (a : 𝟙_ (Over S) ⟶ picardScheme f) :
    baseChangedPicardMorphism f s (b ≫ (leftTranslation a).hom) =
      baseChangedPicardMorphism f s b ≫
        (leftTranslation (fibreSection s a ≫ (picardSchemeBaseChangeIso f s).inv)).hom := by
  let P := Grp.mk (picardScheme f)
  let c := (picardSchemeBaseChangeIso f s).inv
  let : GrpObj ((Over.pullback s).obj P.X) := ((Over.pullback s).mapGrp.obj P).grp
  have : IsMonHom (M := ((Over.pullback s).mapGrp.obj P).X) c :=
    isMonHom_picardSchemeBaseChangeIso_inv f s
  change (Over.pullback s).map (b ≫ (leftTranslation a).hom) ≫ c =
    ((Over.pullback s).map b ≫ c) ≫ (leftTranslation (fibreSection s a ≫ c)).hom
  rw [pullback_translate s P b a, comp_leftTranslation_hom, comp_leftTranslation_hom,
    MonObj.mul_comp, Category.assoc]

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

set_option backward.isDefEq.respectTransparency false in
/-- A point in a proper degree component has a unique integral section and
restricts to precisely the original generic point. -/
theorem existsUnique_section_of_generic_point (D : Over (Spec (.of R))) [IsProper D.hom]
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback (Spec.algebraMap R K)).obj D) :
    ∃! a : 𝟙_ (Over (Spec (.of R))) ⟶ D, fibreSection (Spec.algebraMap R K) a = x := by
  obtain ⟨a, ha, hu⟩ := existsUnique_overSection_extension_over_dvr D x
  refine ⟨a, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (fibreSection_fst _ a).trans ha
    · exact (Over.w _).trans (Over.w _).symm
  · intro b hb
    apply hu b
    rw [← hb, fibreSection_fst]

end
end Lemma42

#print axioms Lemma42.pullback_translate
#print axioms Lemma42.specialize_translate
#print axioms Lemma42.existsUnique_section_of_generic_point
