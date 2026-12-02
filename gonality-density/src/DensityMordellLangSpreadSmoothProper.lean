import DensityMordellLangSpreadProper
import DensityMordellLangSpreadSmooth
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-! # A smooth proper model on an open neighbourhood of the generic point -/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism over the base identifies the structure morphism properties. -/
theorem structureMorphismProperty_iff_of_overIso
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {S : Scheme.{u}} {X Y : Over S}
    (e : X ≅ Y) : P X.hom ↔ P Y.hom := by
  rw [← Over.w e.hom]
  exact MorphismProperty.cancel_left_of_respectsIso P e.hom.left Y.hom

set_option backward.isDefEq.respectTransparency false in
/-- A base-change-stable property can be pulled back along a refinement of the base. -/
theorem property_pullback_of_triangle
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso] [P.IsStableUnderBaseChange]
    {S T V : Scheme.{u}} {j : V ⟶ S} {i : T ⟶ S} {a : V ⟶ T}
    (h : a ≫ i = j) (X : Over S) (hP : P ((Over.pullback i).obj X).hom) :
    P ((Over.pullback j).obj X).hom := by
  apply (structureMorphismProperty_iff_of_overIso P
    ((Over.pullbackCompIsoOfEq h).app X)).mp
  exact MorphismProperty.of_isPullback (P := P)
    (IsPullback.of_hasPullback ((Over.pullback i).obj X).hom a) hP

set_option backward.isDefEq.respectTransparency false in
/-- The generic point viewed in an open neighbourhood is its generic point. -/
theorem opens_genericPoint {S : Scheme.{u}} [IrreducibleSpace S]
    {U : S.Opens} (hη : genericPoint S ∈ U) [IrreducibleSpace U.toScheme] :
    U.ι (genericPoint U.toScheme) = genericPoint S := by
  let x : U.toScheme := ⟨genericPoint S, hη⟩
  have h : IsGenericPoint x Set.univ := by
    change closure {x} = Set.univ
    rw [U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
    change U.ι ⁻¹' closure ({genericPoint S} : Set S) = Set.univ
    rw [genericPoint_closure, Set.preimage_univ]
  rw [(genericPoint_spec U.toScheme).eq h]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A finitely presented model with smooth proper generic fibre becomes smooth and
proper over an open neighbourhood supporting the generic fibre. -/
theorem exists_open_smooth_proper_of_generic
    {S T : Scheme.{u}} [IsNoetherian S] [IrreducibleSpace S]
    (a : T ⟶ S) [Flat a] [Mono a] (ha : Set.range a = {genericPoint S})
    (X : Over S) [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (hS : Smooth ((Over.pullback a).obj X).hom)
    (hP : IsProper ((Over.pullback a).obj X).hom) :
    ∃ (V : Scheme.{u}) (j : V ⟶ S) (b : T ⟶ V), IsOpenImmersion j ∧ b ≫ j = a ∧
      Smooth ((Over.pullback j).obj X).hom ∧ IsProper ((Over.pullback j).obj X).hom := by
  have hX : IsNoetherian X.left := isNoetherian_of_finiteType X.hom
  obtain ⟨Vsep, hSepη, hSep⟩ := exists_open_baseChange_separated_of_generic a ha X
    (show IsSeparated ((Over.pullback a).obj X).hom from inferInstance)
  obtain ⟨Vsm, hSmη, hSm⟩ := exists_open_baseChange_smooth_of_generic a ha X.hom hS
  obtain ⟨U, hAffine, hη, hU⟩ := exists_isAffineOpen_mem_and_subset
    (U := Vsep ⊓ Vsm) (show genericPoint S ∈ Vsep ⊓ Vsm from ⟨hSepη, hSmη⟩)
  have hUvs : U ≤ Vsep := hU.trans inf_le_left
  have hUvm : U ≤ Vsm := hU.trans inf_le_right
  have hUaff : IsAffine U.toScheme := hAffine
  have hUnoeth : IsNoetherian U.toScheme := isNoetherian_of_isOpenImmersion U.ι
  have hUne : Nonempty U.toScheme := ⟨⟨genericPoint S, hη⟩⟩
  have hUirr : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  let Z := (Over.pullback U.ι).obj X
  have hZqc : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom U.ι))
  have hSepZ : IsSeparated Z.hom :=
    property_pullback_of_triangle @IsSeparated (S.homOfLE_ι hUvs) X hSep
  have hSmZ : Smooth Z.hom :=
    property_pullback_of_triangle @Smooth (S.homOfLE_ι hUvm) X hSm
  have hRange : Set.range a ⊆ Set.range U.ι := by
    rw [ha, Scheme.Opens.range_ι]
    exact Set.singleton_subset_iff.mpr hη
  let c := IsOpenImmersion.lift U.ι a hRange
  have hc : c ≫ U.ι = a := IsOpenImmersion.lift_fac _ _ _
  have hcFlat : Flat c := MorphismProperty.of_isPullback (P := @Flat)
    (IsOpenImmersion.isPullback_lift_id a U.ι hRange).flip inferInstance
  have hcu : Set.range c = {genericPoint U.toScheme} := by
    have hcomp : U.ι '' Set.range c = Set.range a := by
      rw [← hc, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    apply U.ι.isOpenEmbedding.injective.image_injective
    rw [hcomp, ha, Set.image_singleton, opens_genericPoint hη]
  have hPZ : IsProper ((Over.pullback c).obj Z).hom :=
    (structureMorphismProperty_iff_of_overIso @IsProper
      ((Over.pullbackCompIsoOfEq hc).app X)).mpr hP
  obtain ⟨W, hWη, hW⟩ := exists_open_baseChange_proper_of_generic_of_separated c hcu Z hPZ
  have hcW : Set.range c ⊆ Set.range W.ι := by
    rw [hcu, Scheme.Opens.range_ι]
    exact Set.singleton_subset_iff.mpr hWη
  let b := IsOpenImmersion.lift W.ι c hcW
  let j := W.ι ≫ U.ι
  have hb : b ≫ j = a := by rw [← Category.assoc, IsOpenImmersion.lift_fac, hc]
  refine ⟨W.toScheme, j, b, inferInstance, hb, ?_, ?_⟩
  · exact property_pullback_of_triangle @Smooth (rfl : W.ι ≫ U.ι = j) X hSmZ
  · exact (structureMorphismProperty_iff_of_overIso @IsProper
      ((Over.pullbackCompIsoOfEq (rfl : W.ι ≫ U.ι = j)).app X)).mp hW

#print axioms exists_open_smooth_proper_of_generic

end
end GonalityDensity
