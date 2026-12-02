import Lemma42AbelFamily
import DensityAbelRepresentedCurveIso
import DensityAbelTranslateFieldExtension

/-! # Transporting the generic translated Abel-image containment -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

section BaseChange

variable {S U C : Scheme.{u}} (f : C ⟶ S)
  [IsProper f] [RelativeDimensionLE 1 f] [HasPicardScheme f] (g : U ⟶ S)
  {d : ℕ} {H T : Over S}
  (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

set_option backward.isDefEq.respectTransparency false in
/-- The containment of a marked image in `W_d` is preserved by arbitrary scalar extension. -/
theorem range_baseChangedPicardMorphism_subset_baseChangedAbel (b : T ⟶ picardScheme f)
    (h : Set.range b.left ⊆ Set.range (effectiveDivisorAbelMorphism f r).left) :
    Set.range (baseChangedPicardMorphism f g b).left ⊆ Set.range (baseChangedAbel f g r).left := by
  let β := effectiveDivisorAbelMorphism f r
  let μ := picardSchemeBaseChangeIso f g
  have hβ : ((Over.pullback g).map β) ≫ μ.inv = baseChangedAbel f g r := by
    rw [← effectiveDivisorAbelMorphism_baseChange f g r, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  have hg := range_subset_after_baseChange g b β h
  rw [← hβ]
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hg (Set.mem_range_self x)
  exact ⟨z, congrArg μ.inv.left hz⟩

local instance baseChangedCurveProper : IsProper (Over.mk (pullback.fst g f)).hom :=
  inferInstanceAs (IsProper (pullback.fst g f))

local instance baseChangedCurveDimension : RelativeDimensionLE 1 (Over.mk (pullback.fst g f)).hom :=
  inferInstanceAs (RelativeDimensionLE 1 (pullback.fst g f))

local instance baseChangedPicardScheme : HasPicardScheme (Over.mk (pullback.fst g f)).hom :=
  (picardSchemeBaseChangeRepresentableBy f g).isRepresentable

variable {X : Over U} [IsProper X.hom] [RelativeDimensionLE 1 X.hom] [HasPicardScheme X.hom]
  (e : X ≅ Over.mk (pullback.fst g f)) {H' : Over U}
  (r' : (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor.RepresentableBy H')

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Containment persists after scalar extension and any specified identification of the
base-changed curve. The target uses its own representing divisor scheme. -/
theorem range_transport_subset_abel (b : T ⟶ picardScheme f)
    (h : Set.range b.left ⊆ Set.range (effectiveDivisorAbelMorphism f r).left) :
    Set.range (baseChangedPicardMorphism f g b ≫ (picardSchemeSourceIso e).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism X.hom r').left := by
  let rG := relativeDivisorBaseChangeRepresentableBy f g (d := d) (H := H) r
  let F := picardSchemeSourceIso e
  let D := degreeDivisorSchemeSourceIso e r' rG
  have he : baseChangedAbel f g r ≫ F.hom =
      D.hom ≫ effectiveDivisorAbelMorphism X.hom r' :=
    effectiveDivisorAbelMorphism_sourceIso e r' rG
  have hg := range_baseChangedPicardMorphism_subset_baseChangedAbel f g r b h
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hg (Set.mem_range_self x)
  refine ⟨D.hom.left z, ?_⟩
  change ((D.hom ≫ effectiveDivisorAbelMorphism X.hom r').left) z =
    F.hom.left ((baseChangedPicardMorphism f g b).left x)
  rw [← he]
  exact congrArg F.hom.left hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The transported marked translate is translation of the transported subgroup map by
the transported point. This applies to an ordinary henselization of a good model and
an isomorphism identifying its generic curve with the scalar extension of the original. -/
theorem range_translated_transport_subset_abel (i : T ⟶ picardScheme f)
    (a : 𝟙_ (Over S) ⟶ picardScheme f)
    (h : Set.range (i ≫ (leftTranslation a).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism f r).left) :
    let μ := picardSchemeBaseChangeIso f g
    let F := picardSchemeSourceIso e
    let a' : 𝟙_ (Over U) ⟶ picardScheme X.hom :=
      Functor.LaxMonoidal.ε (Over.pullback g) ≫ (Over.pullback g).map a ≫ μ.inv ≫ F.hom
    let i' := (Over.pullback g).map i ≫ μ.inv ≫ F.hom
    Set.range (i' ≫ (leftTranslation a').hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism X.hom r').left := by
  let μ := picardSchemeBaseChangeIso f g
  let F := picardSchemeSourceIso e
  let P := Grp.mk (picardScheme f)
  let p := Over.pullback g
  let : GrpObj ((Over.pullback g).obj (picardScheme f)) :=
    inferInstanceAs (GrpObj ((Over.pullback g).mapGrp.obj (Grp.mk (picardScheme f))).X)
  have hμ : IsMonHom μ.inv :=
    isMonHom_picardSchemeBaseChangeIso_inv f g
  have hF : IsMonHom F.hom := isMonHom_picardSchemeSourceIso_hom e
  have he : baseChangedPicardMorphism f g (i ≫ (leftTranslation a).hom) ≫ F.hom =
      (p.map i ≫ μ.inv ≫ F.hom) ≫ (leftTranslation
        (Functor.LaxMonoidal.ε p ≫ p.map a ≫ μ.inv ≫ F.hom)).hom := by
    change (p.map (i ≫ (leftTranslation a).hom) ≫ μ.inv) ≫ F.hom = _
    rw [map_comp_leftTranslation_hom p P, Category.assoc, Category.assoc,
      leftTranslation_hom_comp (μ.inv ≫ F.hom)]
    simp only [Category.assoc]
  have hR := range_transport_subset_abel f g r e r' (i ≫ (leftTranslation a).hom) h
  rw [he] at hR
  exact hR

end BaseChange

#print axioms range_baseChangedPicardMorphism_subset_baseChangedAbel
#print axioms range_transport_subset_abel
#print axioms range_translated_transport_subset_abel

end
end Lemma42
