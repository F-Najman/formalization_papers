import DensityMordellLangQuotientReduction
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense

/-!
# Geometric integrality of the rationally dense locus

The arithmetic non-density theorem need only accept geometrically integral
reduced closed subvarieties. A rational point in the dense smooth locus
proves that hypothesis for any rationally dense integral scheme over a
perfect field.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [PerfectField k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
private theorem geometricallyIntegral_of_dense_smooth_open
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ B) [LocallyOfFiniteType f]
    (V : X.Opens) (hv : Dense (V : Set X))
    (hGI : GeometricallyIntegral (V.ι ≫ f)) : GeometricallyIntegral f := by
  rw [geometricallyIntegral_iff]
  intro L _ y Y p q h
  have hRed : GeometricallyReduced f := inferInstance
  have hYRed : IsReduced Y := GeometricallyReduced.geometrically_isReduced y p q h
  have hYFlat : Flat p := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  let j := pullback.fst p V.ι
  let jV := pullback.snd p V.ι
  have hSquare : IsPullback j jV p V.ι := IsPullback.of_hasPullback _ _
  have hW := (hSquare.paste_horiz h.flip).flip
  have hWint : IsIntegral (pullback p V.ι) :=
    GeometricallyIntegral.geometrically_isIntegral y jV (j ≫ q) hW
  have hj : DenseRange j := by
    rw [DenseRange, Scheme.Pullback.range_fst_of_isPullback hSquare, Scheme.Opens.range_ι]
    have hη : genericPoint X ∈ (V : Set X) := (genericPoint_spec X).mem_open_set_iff V.isOpen |>.2
      (by simpa using hv.nonempty)
    intro z
    obtain ⟨z', hsp, hz'⟩ := Flat.generalizingMap p (genericPoint_specializes (p z))
    exact hsp.mem_closed isClosed_closure (subset_closure (by
      change p z' ∈ (V : Set X)
      rwa [hz']))
  have hIrr : IrreducibleSpace Y := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set Y)
    rw [← hj.closure_eq]
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

set_option backward.isDefEq.respectTransparency false in
/-- A single smooth rational point certifies geometric integrality of a
possibly singular integral factor over a perfect field. -/
theorem geometricallyIntegral_of_smooth_rationalPoint (X : Over B)
    [IsIntegral X.left] [LocallyOfFiniteType X.hom] (s : U ⟶ X)
    (hx : evaluateSection s ∈ X.hom.smoothLocus) : GeometricallyIntegral X.hom := by
  let V := X.hom.smoothLocus
  let x := evaluateSection s
  have hxV : x ∈ V := hx
  have hFp : LocallyOfFinitePresentation X.hom :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType).2 inferInstance
  have hDV : Dense (V : Set X.left) := X.hom.dense_smoothLocus_of_perfectField
  have hRange : Set.range s.left ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    have hU : Subsingleton (U).left := by rw [Over.tensorUnit_left]; infer_instance
    have ht : t = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [ht]
    have hEval : s.left (IsLocalRing.closedPoint k) = x := rfl
    rwa [hEval]
  let sf := IsOpenImmersion.lift V.ι s.left hRange
  have hsf : sf ≫ (V.ι ≫ X.hom) = 𝟙 B := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w s
  have hVconn : ConnectedSpace V.toScheme := by
    have hVNonempty : Nonempty V.toScheme := ⟨⟨x, hxV⟩⟩
    infer_instance
  have hVsm : Smooth (V.ι ≫ X.hom) := X.hom.smooth_smoothLocus_ι_comp
  exact geometricallyIntegral_of_dense_smooth_open X.hom V hDV
    (Smooth.geometricallyIntegral_of_section hsf)

set_option backward.isDefEq.respectTransparency false in
/-- An integral finite-type scheme over a perfect field is geometrically
integral if its rational points are Zariski dense. -/
theorem geometricallyIntegral_of_dense_rationalPoints (X : Over B)
    [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (hDense : Dense (rationalPointSet X)) : GeometricallyIntegral X.hom := by
  let V := X.hom.smoothLocus
  have hFp : LocallyOfFinitePresentation X.hom :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType).2 inferInstance
  have hDV : Dense (V : Set X.left) := X.hom.dense_smoothLocus_of_perfectField
  obtain ⟨x, hxV, hxRat⟩ := hDense.inter_open_nonempty (V : Set X.left) V.isOpen hDV.nonempty
  obtain ⟨s, hs⟩ := hxRat
  apply geometricallyIntegral_of_smooth_rationalPoint X s
  change evaluateSection s = x at hs
  rw [hs]
  exact hxV

set_option backward.isDefEq.respectTransparency false in
/-- The reduced closed subvariety of an abelian variety determined by a
rationally dense irreducible closed set is geometrically integral. -/
theorem geometricallyIntegral_closedSubvariety_of_dense_rationalPoints
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z) (hIrr : IsIrreducible Z)
    (hDense : closure (Z ∩ rationalPointSet J.toOver) = Z) :
    GeometricallyIntegral ((Scheme.IdealSheafData.vanishingIdeal
      (X := J.toScheme) ⟨Z, hZ⟩).subschemeι ≫ J.toOver.hom) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩
  let X : Over B := Over.mk (I.subschemeι ≫ J.toOver.hom)
  let e : X ⟶ J.toOver := Over.homMk I.subschemeι
  have he : IsClosedImmersion e.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hRange : Set.range e.left = Z := by
    change Set.range I.subschemeι = Z
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hRat : e.left '' rationalPointSet X = Z ∩ rationalPointSet J.toOver := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨hRange ▸ Set.mem_range_self _, ⟨s ≫ e, evaluateSection_comp s e⟩⟩
    · rintro ⟨hZx, s, rfl⟩
      obtain ⟨t, ht⟩ := exists_section_factoring_closedImmersion e s (hRange.symm ▸ hZx)
      exact ⟨evaluateSection t, ⟨t, rfl⟩, (evaluateSection_comp t e).symm.trans
        (congrArg evaluateSection ht)⟩
  have hDenseX : Dense (rationalPointSet X) := by
    rw [Dense, e.left.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      hRat, hDense, ← hRange]
    exact fun x => Set.mem_range_self x
  have hInt : IsIntegral X.left :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal (Z := ⟨Z, hZ⟩) hIrr
  have hFp : LocallyOfFiniteType X.hom :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ J.toOver.hom))
  exact geometricallyIntegral_of_dense_rationalPoints X hDenseX

/-- Restricting the arithmetic non-density hypothesis to geometrically integral
subvarieties gives the same coset-cover input. -/
theorem mordellLangFiniteStabilizerNonDensity_of_geometricallyIntegral
    {L : Type u} [Field L] [Algebra k L]
    (hArithmetic : ∀ (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z),
      GeometricallyIntegral ((Scheme.IdealSheafData.vanishingIdeal
        (X := J.toScheme) ⟨Z, hZ⟩).subschemeι ≫ J.toOver.hom) →
      ¬ Z.Subsingleton →
      (translationStabilizerLocus (J.baseChange L)
        (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite →
      closure (Z ∩ rationalPointSet J.toOver) ≠ Z) :
    MordellLangFiniteStabilizerNonDensity (L := L) k := by
  intro J Z hZ hIrr hPositive hStab hDense
  exact hArithmetic J Z hZ (geometricallyIntegral_closedSubvariety_of_dense_rationalPoints
    J Z hZ hIrr hDense) hPositive hStab hDense

end
end GonalityDensity

#print axioms GonalityDensity.geometricallyIntegral_of_dense_rationalPoints
#print axioms GonalityDensity.geometricallyIntegral_closedSubvariety_of_dense_rationalPoints
#print axioms GonalityDensity.mordellLangFiniteStabilizerNonDensity_of_geometricallyIntegral
