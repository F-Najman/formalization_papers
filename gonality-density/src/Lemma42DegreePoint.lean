import Lemma42AbelContainment
import DensityPicardDegreeComponentClosed

/-! # The translated generic point over an isomorphic arithmetic curve -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {S C : Scheme.{u}} (p : C ⟶ S)
  [IsProper p] [RelativeDimensionLE 1 p] [SmoothOfRelativeDimension 1 p]
  [GeometricallyConnected p] [HasPicardScheme p]
  {d : ℕ} [HasPicardComponent p (d : ℤ)]
  {H : Over S} (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)

set_option backward.isDefEq.respectTransparency false in
/-- The Abel image lies in its own Picard degree component, including on an
unpointed family. -/
theorem effectiveDivisorAbel_factors_degree :
    effectiveDivisorComponentAbelMorphism p r (picardComponentRepresentableBy p (d : ℤ)) ≫
      picardComponentι p (d : ℤ) = effectiveDivisorAbelMorphism p r := by
  apply (picardSchemeRepresentableBy p).homEquiv.injective
  rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  have ha := homEquiv_comp_effectiveDivisorComponentAbelMorphism p r
    (picardComponentRepresentableBy p (d : ℤ)) (𝟙 H)
  have hb := homEquiv_comp_effectiveDivisorAbelMorphism p r (𝟙 H)
  simpa only [Category.id_comp] using ha.trans hb.symm

set_option backward.isDefEq.respectTransparency false in
/-- A translated group homomorphism in W_d sends the identity to the given
translating point. On a reduced base that point factors through Pic^d. -/
theorem exists_degree_point_of_translate_in_abel [IsReduced S]
    [IsClosedImmersion (picardComponentι p (d : ℤ)).left]
    (G : Grp (Over S)) (i : G.X ⟶ picardScheme p) [IsMonHom i]
    (x : 𝟙_ (Over S) ⟶ picardScheme p)
    (h : Set.range (i ≫ (leftTranslation x).hom).left ⊆ Set.range (effectiveDivisorAbelMorphism p r).left) :
    ∃ a : 𝟙_ (Over S) ⟶ picardComponent p (d : ℤ), a ≫ picardComponentι p (d : ℤ) = x := by
  let c := picardComponentι p (d : ℤ)
  have hunit : η[G.X] ≫ (i ≫ (leftTranslation x).hom) = x := by
    rw [← Category.assoc, IsMonHom.one_hom, comp_leftTranslation_hom]
    rw [MonObj.one_eq_one, _root_.mul_one]
    rw [show toUnit (𝟙_ (Over S)) = 𝟙 _ from toUnit_unique _ _, Category.id_comp]
  have hr : Set.range x.left ⊆ Set.range c.left := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := h (Set.mem_range_self (η[G.X].left y))
    refine ⟨(effectiveDivisorComponentAbelMorphism p r (picardComponentRepresentableBy p (d : ℤ))).left z, ?_⟩
    change ((effectiveDivisorComponentAbelMorphism p r (picardComponentRepresentableBy p (d : ℤ)) ≫ c).left) z = _
    rw [effectiveDivisorAbel_factors_degree p r]
    exact hz.trans (congrArg (fun m ↦ m.left y) hunit)
  have : IsReduced (𝟙_ (Over S)).left := inferInstanceAs (IsReduced S)
  obtain ⟨a, ha, _⟩ := existsUnique_lift_closedImmersion_of_range_subset x.left c.left hr
  refine ⟨Over.homMk a ?_, Over.OverMorphism.ext ha⟩
  rw [← Over.w c, ← Category.assoc, ha, Over.w x]

end
end Lemma42

#print axioms Lemma42.exists_degree_point_of_translate_in_abel
