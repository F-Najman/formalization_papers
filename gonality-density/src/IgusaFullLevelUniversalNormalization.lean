import IgusaFullLevelUniversalProperComponent
import IgusaUniquePlace
import TauCeti.AlgebraicGeometry.Normalization.IsIso

/-!
# Normalized proper models of the primitive Igusa covers

The primitive cover is finite and integral on the smooth full-level component. Its
function field gives a finite normalization of the proper full-level component.
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section FiniteCover

variable {X S Y : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsIntegral Y]
  (f : X ⟶ S) (j : S ⟶ Y)

/-- The generic morphism of the finite cover, viewed over the proper base. -/
abbrev coverGenericMap : Spec X.functionField ⟶ Y :=
  (X.fromSpecStalk (genericPoint X) ≫ f) ≫ j

variable [IsOpenImmersion j] [Surjective f]

instance coverGenericMap_dominant : IsDominant (coverGenericMap f j) := by
  have : IsDominant j := isDominant_of_isOpenImmersion j
  have : IsDominant (X.fromSpecStalk (genericPoint X)) :=
    IgusaIntegralCover.stalk_dominant X _
  infer_instance

variable [QuasiSeparatedSpace Y]

instance coverGenericMap_quasiCompact : QuasiCompact (coverGenericMap f j) :=
  quasiCompact_of_compactSpace _

instance coverGenericMap_quasiSeparated : QuasiSeparated (coverGenericMap f j) :=
  inferInstanceAs (QuasiSeparated (X.fromSpecStalk (genericPoint X) ≫ f ≫ j))

/-- The normalization of the base in the function field of the finite cover. -/
abbrev coverNormalization : Scheme.{u} := (coverGenericMap f j).normalization

/-- The natural morphism of the normalization to the base. -/
abbrev coverNormalizationMap : coverNormalization f j ⟶ Y :=
  (coverGenericMap f j).fromNormalization

instance coverNormalization_integral : IsIntegral (coverNormalization f j) := by
  let g := coverGenericMap f j
  have : IsNormalScheme g.normalization := isNormalScheme_normalization_of_field g
  have : QuasiCompact g.toNormalization := quasiCompact_of_noetherianSpace_source _
  have : IsDominant g.toNormalization := inferInstance
  have : IrreducibleSpace g.normalization := g.toNormalization.irreducibleSpace_of_isDominant
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩

variable [IsFinite f] [Flat f] {K : Type u} [Field K]
  (m : Y ⟶ Spec (.of K)) [LocallyOfFiniteType m]

omit [QuasiSeparatedSpace Y] in
private theorem coverExtension_finite :
    letI := (f ≫ j).functionFieldMap.hom.toAlgebra
    FiniteDimensional Y.functionField X.functionField := by
  let ρ := (f ≫ j).functionFieldMap.hom
  let := ρ.toAlgebra
  have hfd : Module.finrank Y.functionField X.functionField =
      Module.finrank ρ.fieldRange X.functionField :=
    Algebra.finrank_eq_of_equiv_equiv ρ.rangeRestrictFieldEquiv (.refl _)
      (by ext; simp [Subfield.algebraMap_ofSubfield, RingHom.algebraMap_toAlgebra])
  have hρ : ρ.fieldRange = f.functionFieldMap.hom.fieldRange := by
    ext t
    change (∃ b, ρ b = t) ↔ ∃ b, f.functionFieldMap.hom b = t
    have hcomp (b : Y.functionField) : ρ b = f.functionFieldMap.hom (j.functionFieldMap.hom b) := by
      simp [ρ]
    have hsurj : Function.Surjective j.functionFieldMap.hom :=
      (asIso j.functionFieldMap).commRingCatIsoToRingEquiv.surjective
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨_, (hcomp b).symm.trans hb⟩, fun ⟨b, hb⟩ ↦ by
      obtain ⟨a, ha⟩ := hsurj b
      exact ⟨a, (hcomp a).trans ((congrArg f.functionFieldMap.hom ha).trans hb)⟩⟩
  apply Module.finite_of_finrank_pos
  rw [hfd, hρ, ← f.finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint S)]
  exact (Scheme.Hom.one_le_finrank_iff_surjective f).mpr inferInstance _

include m in
/-- The normalization in the finite extension of rational function fields is finite. -/
theorem coverNormalization_finite : IsFinite (coverNormalizationMap f j) := by
  let ρ := (f ≫ j).functionFieldMap.hom
  let := ρ.toAlgebra
  have : FiniteDimensional Y.functionField X.functionField := coverExtension_finite f j
  have h := isFinite_fromNormalization_of_locallyOfFiniteType m X.functionField
  have he : Spec.map (CommRingCat.ofHom (algebraMap Y.functionField X.functionField)) ≫
      Y.fromSpecStalk (genericPoint Y) = coverGenericMap f j :=
    (f ≫ j).SpecMap_functionFieldMap_fromSpecStalk.trans (Category.assoc _ _ _).symm
  have hg (g : Spec X.functionField ⟶ Y)
      (e : Spec.map (CommRingCat.ofHom (algebraMap Y.functionField X.functionField)) ≫
        Y.fromSpecStalk (genericPoint Y) = g) [QuasiCompact g] [QuasiSeparated g] :
      IsFinite g.fromNormalization := by
    subst g
    exact h
  exact hg _ he

include m in
/-- The finite normalized cover is surjective over the proper component. -/
theorem coverNormalization_surjective : Surjective (coverNormalizationMap f j) := by
  have : IsFinite (coverNormalizationMap f j) := coverNormalization_finite f j m
  exact surjective_of_isDominant_of_isClosed_range _
    (coverNormalizationMap f j).isClosedMap.isClosed_range

include m in
/-- The normalization of the finite cover of a base curve is regular. -/
theorem coverNormalization_regular (hY : topologicalKrullDim Y ≤ 1) :
    IsRegular (coverNormalization f j) := by
  have : IsFinite (coverNormalizationMap f j) := coverNormalization_finite f j m
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian m
  exact isRegular_normalization_of_field hY (coverGenericMap f j)

variable [IsProper m]

omit [LocallyOfFiniteType m] in
/-- The finite normalized cover is proper over the ground field. -/
theorem coverNormalization_proper : IsProper (coverNormalizationMap f j ≫ m) := by
  have : IsFinite (coverNormalizationMap f j) := coverNormalization_finite f j m
  infer_instance

omit [LocallyOfFiniteType m] in
/-- Over a perfect field the normalized cover of a proper curve is smooth. -/
theorem coverNormalization_smooth [PerfectField K] (hY : topologicalKrullDim Y ≤ 1) :
    Smooth (coverNormalizationMap f j ≫ m) := by
  have : IsProper (coverNormalizationMap f j ≫ m) := coverNormalization_proper f j m
  have : IsRegular (coverNormalization f j) := coverNormalization_regular f j m hY
  exact (coverNormalizationMap f j ≫ m).smooth_of_isRegularLocalRing_stalk

omit [LocallyOfFiniteType m] in
/-- In dimension one the normalized cover is a smooth proper curve. -/
theorem coverNormalization_smoothOfRelativeDimension [PerfectField K]
    (hY : topologicalKrullDim Y = 1) :
    SmoothOfRelativeDimension 1 (coverNormalizationMap f j ≫ m) := by
  let t := coverNormalizationMap f j
  have : IsFinite t := coverNormalization_finite f j m
  have : Surjective t := coverNormalization_surjective f j m
  have : Smooth (t ≫ m) := coverNormalization_smooth f j m hY.le
  have hdim := (t.topologicalKrullDim_eq_of_isClosedMap_of_surjective t.isClosedMap).trans hY
  exact smoothOfRelativeDimension_of_topologicalKrullDim_eq (t ≫ m) (by exact_mod_cast hdim)

#print axioms coverNormalization_finite
#print axioms coverNormalization_regular

end FiniteCover

end

end IgusaFullLevelUniversal
