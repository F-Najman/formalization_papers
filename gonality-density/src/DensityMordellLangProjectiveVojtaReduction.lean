import DensityMordellLangActualProjectiveHeight
import DensityMordellLangVojtaHeightComparison
import DensityMordellLangReducedWeightedGeometry

/-!
# Finite-stabilizer non-density from projective Vojta inequalities
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [NumberField k] [Field L] [Algebra k L]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
/-- The actual symmetric projective height inequality implies the ordered
gap. The quadratic Northcott height gives finite generation and transfers
the inequality to the Euclidean realization of the point group. -/
theorem rationalOrderedHeightGap_of_projectiveAbelianVojtaLowerBound
    {J : AbelianVariety k} {X : Over B} (e : X ⟶ J.toOver) [Mono e]
    (D : AbelianProjectiveHeightData J)
    (hLower : RationalAbelianVojtaHeightLowerBound e D.pointHeight) :
    Nonempty (RationalOrderedHeightGap X) := by
  have : Northcott D.quadraticHeight := D.northcott
  have : Module.Finite ℤ (Additive (U ⟶ J.toOver)) :=
    moduleFinite_rationalPointGroup_of_quadraticNorthcott J D.quadraticHeight D.height_nonnegative
  have hClose (t : U ⟶ J.toOver) :
      |D.quadraticHeight (Additive.ofMul t) - D.pointHeight t| ≤ D.comparisonBound :=
    D.height_comparison (Additive.ofMul t)
  have hQ := rationalAbelianVojtaHeightLowerBound_transfer_boundedHeight
    e D.pointHeight (fun t ↦ D.quadraticHeight (Additive.ofMul t))
    D.comparisonBound D.comparisonBound_nonnegative hClose hLower
  exact rationalOrderedHeightGap_of_abelianVojtaLowerBound e D.quadraticHeight hQ

/-- The remaining Vojta inequality on actual finitely stabilized models,
for a symmetric projective realization on the ambient abelian variety. -/
def NumberFieldFiniteStabilizerVojtaLowerBounds (k L : Type u) [Field k] [NumberField k]
    [Field L] [Algebra k L] : Prop :=
  ∀ (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z),
    GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom →
    ¬ Z.Subsingleton →
    (translationStabilizerLocus (J.baseChange L)
      (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite →
    ∃ D : AbelianProjectiveHeightData J,
      RationalAbelianVojtaHeightLowerBound (mordellLangReducedInclusion J Z hZ) D.pointHeight

set_option backward.isDefEq.respectTransparency false in
/-- The projective weighted inequality on the actual reduced subvarieties
is enough for the arithmetic non-density input to Mordell–Lang. -/
theorem mordellLangFiniteStabilizerNonDensity_of_projectiveVojtaLowerBounds
    [PerfectField k] (hLower : NumberFieldFiniteStabilizerVojtaLowerBounds k L) :
    MordellLangFiniteStabilizerNonDensity (L := L) k := by
  apply mordellLangFiniteStabilizerNonDensity_of_orderedHeightGap
  intro J Z hZ hInt hPos hStab
  obtain ⟨D, hD⟩ := hLower J Z hZ hInt hPos hStab
  let e := mordellLangReducedInclusion J Z hZ
  have : IsClosedImmersion e.left := isClosedImmersion_mordellLangReducedInclusion J Z hZ
  have : Mono e := Over.mono_of_mono_left e
  exact rationalOrderedHeightGap_of_projectiveAbelianVojtaLowerBound e D hD

/-- If the lower bound is supplied for the symmetric embeddings of
projective abelian varieties, the canonical height data can be constructed
inside the non-density argument. -/
theorem numberFieldFiniteStabilizerVojtaLowerBounds_of_projective
    (hProjective : ∀ J : AbelianVariety k, letI : J.toScheme.Over B := ⟨J.toOver.hom⟩
      J.toScheme.IsProjectiveOver k)
    (hLower : ∀ (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z),
      GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom →
      ¬ Z.Subsingleton →
      (translationStabilizerLocus (J.baseChange L)
        (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite →
      ∀ D : AbelianProjectiveHeightData J,
        RationalAbelianVojtaHeightLowerBound (mordellLangReducedInclusion J Z hZ) D.pointHeight) :
    NumberFieldFiniteStabilizerVojtaLowerBounds k L := by
  intro J Z hZ hInt hPos hStab
  let _ : J.toScheme.Over B := ⟨J.toOver.hom⟩
  have : J.toScheme.IsProjectiveOver k := hProjective J
  obtain ⟨D⟩ := nonempty_abelianProjectiveHeightData_of_projective J
  exact ⟨D, hLower J Z hZ hInt hPos hStab D⟩

#print axioms rationalOrderedHeightGap_of_projectiveAbelianVojtaLowerBound
#print axioms mordellLangFiniteStabilizerNonDensity_of_projectiveVojtaLowerBounds
#print axioms numberFieldFiniteStabilizerVojtaLowerBounds_of_projective

end
end GonalityDensity
