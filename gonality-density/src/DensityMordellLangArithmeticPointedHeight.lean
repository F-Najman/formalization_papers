import DensityMordellLangQuotientRound4ArithmeticAssembly
import DensityMordellLangPointedProfilePointOrCut
import DensityMordellLangPointedFiniteDifference

/-! # The number-field one-coordinate height bound from projective descent -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry TopologicalSpace MvPolynomial Finset

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

set_option backward.isDefEq.respectTransparency false in
theorem positivePointedProfileCut_of_finiteDifference
    (D : AbelianProjectiveHeightData J) {N : ℕ} (idx : Fin (N+2) ≃ D.index)
    {X : Over S} (e : X ⟶ J.toOver) [IsClosedImmersion e.left]
    {n : ℕ} (hn : 0 < n) (O : (∏ᶜ fun _ : Fin (n+1) ↦ X).left.Opens)
    (hfin : HasPointedFiniteDifference D idx e O) : PositivePointedProfileCut D idx e O := by
  classical
  let := D.finiteIndex
  intro dim codim m bound hpos hshape
  obtain ⟨g,L,A,B,hA,hB,_,step⟩ :=
    exists_point_or_cut_for_positive_pointed_profile D idx hn dim codim m (fun _ ↦ bound) (fun _ ↦ bound) hpos hshape
  refine ⟨g,L,A,B,hA.le,hB.le,?_⟩
  intro p hp xp v r hshape' hb hg
  have hsize := (pointedProductSize_le_iff v bound).mp hb
  exact step X e p v (fun j ↦ (hshape' j).1) (fun j ↦ (hshape' j).2.1)
    (fun j ↦ (hshape' j).2.2) (fun j ↦ (hsize j).2.1) (fun j ↦ (hsize j).2.2)
    (hfin p hp v) r hg

/-- The dyadic Vojta one-coordinate estimate for every positive-dimensional
geometrically integral reduced subvariety of an abelian variety over a
number field with finite geometric stabilizer. -/
theorem numberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds
    (k L : Type u) [Field k] [NumberField k] [Field L] [Algebra k L] [IsAlgClosed L] [CharZero L] :
    NumberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds k L := by
  apply numberFieldDyadicOneCoordinate_of_positivePointedProfiles
  intro J D N idx X hInt e hClosed n hn O hfin
  exact positivePointedProfileCut_of_finiteDifference D idx e hn O hfin

/-- For an abelian variety over a number field, its rational points in a
closed subvariety admit the finite coset cover needed in the Picard argument. -/
theorem numberField_mordellLangRationalCosetCover (J : AbelianVariety k) :
    MordellLangRationalCosetCover J :=
  mordellLangRationalCosetCover_of_abelianSubvarietySchemeQuotients
    (mordellLangFiniteStabilizerNonDensity_of_dyadicOneCoordinateHeightBounds
      (numberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds k (AlgebraicClosure k)))
    abelianSubvarietySchemeQuotients_of_charZero J

end GonalityDensity

#print axioms GonalityDensity.numberFieldFiniteStabilizerDyadicOneCoordinateHeightBounds

#print axioms GonalityDensity.numberField_mordellLangRationalCosetCover
