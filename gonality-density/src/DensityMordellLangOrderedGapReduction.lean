import DensityMordellLangRapidTuples

/-!
# The arithmetic finite-stabilizer input from ordered height gaps
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [PerfectField k] [Field L] [Algebra k L]

/-- The canonical reduced model of a closed locus in an abelian variety. -/
abbrev mordellLangReducedSubvariety (J : AbelianVariety k) (Z : Set J.toScheme)
    (hZ : IsClosed Z) : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩).subschemeι ≫
    J.toOver.hom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 350000 in
/-- Higher-dimensional finite-stabilizer non-density follows from the stated height-gap data
on the geometrically integral reduced closed subvarieties to which it applies. -/
theorem mordellLangFiniteStabilizerNonDensity_of_orderedHeightGap
    (hGap : ∀ (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z),
      GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom →
      ¬ Z.Subsingleton →
      (translationStabilizerLocus (J.baseChange L)
        (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite →
      Nonempty (RationalOrderedHeightGap (mordellLangReducedSubvariety J Z hZ))) :
    MordellLangFiniteStabilizerNonDensity (L := L) k := by
  apply mordellLangFiniteStabilizerNonDensity_of_geometricallyIntegral
  intro J Z hZ hGeo hPositive hStab hDense
  let I := Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩
  let X := mordellLangReducedSubvariety J Z hZ
  let e : X ⟶ J.toOver := Over.homMk I.subschemeι
  have he : IsClosedImmersion e.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hRange : Set.range e.left = Z := by
    change Set.range I.subschemeι = Z
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hNontrivial : Nontrivial X.left := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    apply hPositive
    rw [← hRange]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact congrArg e.left (h.elim x y)
  have hRat : e.left '' rationalPointSet X = Z ∩ rationalPointSet J.toOver := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨hRange ▸ Set.mem_range_self _, ⟨s ≫ e, evaluateSection_comp s e⟩⟩
    · rintro ⟨hx, s, rfl⟩
      obtain ⟨t, ht⟩ := exists_section_factoring_closedImmersion e s (hRange.symm ▸ hx)
      exact ⟨evaluateSection t, ⟨t, rfl⟩, (evaluateSection_comp t e).symm.trans
        (congrArg evaluateSection ht)⟩
  have hDenseX : Dense (rationalPointSet X) := by
    rw [Dense, e.left.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      hRat, hDense, ← hRange]
    exact fun x => Set.mem_range_self x
  obtain ⟨G⟩ := hGap J Z hZ hGeo hPositive hStab
  have hIntegral : GeometricallyIntegral X.hom := hGeo
  have hInt : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have hIrr : IrreducibleSpace X.left := inferInstance
  have hSep : IsSeparated X.hom :=
    inferInstanceAs (IsSeparated (I.subschemeι ≫ J.toOver.hom))
  have hFp : LocallyOfFinitePresentation X.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
      (inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ J.toOver.hom)))
  exact G.not_dense_rationalPointSet hDenseX

end
end GonalityDensity

#print axioms GonalityDensity.mordellLangFiniteStabilizerNonDensity_of_orderedHeightGap
