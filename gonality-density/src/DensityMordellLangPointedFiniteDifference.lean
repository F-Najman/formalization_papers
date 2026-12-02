import DensityMordellLangGlobalPointedHeight
import DensityMordellLangPointedSubproduct
import DensityMordellLangUnconditionalAbelianProjectiveHeight
import DensityMordellLangCommonFiniteDifferenceOpen
import DensityMordellLangActualProductFrameCharts

/-! # The finite difference open for all pointed subproducts in the global height proof -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry TopologicalSpace MvPolynomial Finset

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

/-- The difference on each descended product is finite and surjective over
a nonempty open of its image. This holds for every tuple retained in O. -/
def HasPointedFiniteDifference (D : AbelianProjectiveHeightData J) {N : ℕ}
    (idx : Fin (N+1) ≃ D.index) {X : Over S} (e : X ⟶ J.toOver) {n : ℕ}
    (O : (∏ᶜ fun _ : Fin (n+1) ↦ X).left.Opens) : Prop :=
  letI := D.finiteIndex
  let Y (_ : Fin (n+1)) := X
  ∀ (p : U ⟶ ∏ᶜ Y), rationalSectionValue p ∈ O →
    ∀ v : ∀ j, PointedProjectiveFactor idx X (e.left ≫ D.embedding) (p ≫ Pi.π Y j).left,
      let f := (weightedAbelianDifference (fun j ↦ (v j).incl ≫ e) (fun _ ↦ 1)).left
      ∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧ IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V)

set_option backward.isDefEq.respectTransparency false in
/-- A finite geometric stabilizer supplies, before any choice of rational
points or weights, the common open used in the fixed-profile estimates. -/
theorem exists_pointed_finite_difference_open
    {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L] [CharZero L]
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hInt : GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom)
    (hStab : (translationStabilizerLocus (J.baseChange L)
      ((pullback.fst J.toOver.hom (Spec.algebraMap k L)) ⁻¹' Z)).Finite)
    (D : AbelianProjectiveHeightData J) {N : ℕ} (idx : Fin (N+1) ≃ D.index) :
    let X := mordellLangReducedSubvariety J Z hZ
    let e := mordellLangReducedInclusion J Z hZ
    ∃ n : ℕ, 0 < n ∧ ∃ O : (∏ᶜ fun _ : Fin (n+1) ↦ X).left.Opens,
      (O : Set ((∏ᶜ fun _ : Fin (n+1) ↦ X).left)).Nonempty ∧ HasPointedFiniteDifference D idx e O := by
  intro X e
  obtain ⟨n,hn,O,hO,ho⟩ := exists_common_unit_difference_open_of_reducedSubvariety J Z hZ hInt hStab
  refine ⟨n,hn,O,hO,?_⟩
  let := D.finiteIndex
  intro p hp v
  obtain ⟨q,_,_,_,_,hq⟩ := exists_pointed_subproduct_section p v
  have hClosed : ∀ j, IsClosedImmersion (v j).incl.left := fun j ↦ (v j).closed
  obtain ⟨V,hV,hfin,hsurj⟩ := ho (fun j ↦ (v j).incl) (rationalSectionValue q) (hq ▸ hp)
  exact ⟨V,⟨_,hV⟩,hfin,hsurj⟩

/-- This reduction installs the actual abelian projective height and common
open needed for the unconditional arithmetic descent. -/
theorem numberFieldDyadicOneCoordinate_of_positivePointedProfiles
    {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L] [CharZero L]
    (positive : ∀ (J : AbelianVariety k) (D : AbelianProjectiveHeightData J) {N : ℕ}
      (idx : Fin (N+2) ≃ D.index) {X : Over S} [IsIntegral X.left]
      (e : X ⟶ J.toOver) [IsClosedImmersion e.left] {n : ℕ}, 0 < n →
      ∀ O : (∏ᶜ fun _ : Fin (n+1) ↦ X).left.Opens,
        HasPointedFiniteDifference D idx e O → PositivePointedProfileCut D idx e O) :
    NumberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds k L := by
  intro J Z hZ hInt _ hStab
  let X := mordellLangReducedSubvariety J Z hZ
  let e := mordellLangReducedInclusion J Z hZ
  have : GeometricallyIntegral X.hom := hInt
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : IsClosedImmersion e.left := isClosedImmersion_mordellLangReducedInclusion J Z hZ
  obtain ⟨D⟩ := nonempty_abelianProjectiveHeightData J
  obtain ⟨N,idx,_⟩ := exists_reindexed_projectiveHeightPolarization D
  obtain ⟨n,hn,O,hO,hfin⟩ := exists_pointed_finite_difference_open J Z hZ hInt hStab D idx
  exact ⟨D,rationalDyadicOneCoordinate_of_positivePointedProfileCut D idx e hn O hO (positive J D idx e hn O hfin)⟩

end GonalityDensity

#print axioms GonalityDensity.exists_pointed_finite_difference_open
#print axioms GonalityDensity.numberFieldDyadicOneCoordinate_of_positivePointedProfiles
