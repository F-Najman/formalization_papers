import DensityMordellLangAbelianPolarizationMordellWeil
import DensityMordellLangMordellWeilFromTwists

/-!
# Actual canonical height data on a projective abelian variety
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [NumberField k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)
local notation "PGrad[" α "]" => MvPolynomial.homogeneousSubmodule α k
local notation "P[" α "]" => Proj PGrad[α]
local notation "pbase[" α "]" => Proj.toSpecCoeff PGrad[α]
local notation "twist[" α "]" => LineBundleClass.mk (polynomialProjectiveTwist k α 1)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A symmetric projective embedding of an abelian variety, actual coordinates
of its rational points, and a canonical quadratic height uniformly close to
the height of those coordinates. -/
structure AbelianProjectiveHeightData (J : AbelianVariety k) where
  index : Type u
  finiteIndex : Fintype index
  nontrivialIndex : Nontrivial index
  embedding : J.toScheme ⟶ P[index]
  closedEmbedding : IsClosedImmersion embedding
  overBase : embedding ≫ pbase[index] = J.toOver.hom
  symmetricClass :
    LineBundleClass.pullback (ι[J.toOver]).left (LineBundleClass.pullback embedding (twist[index])) =
      LineBundleClass.pullback embedding (twist[index])
  coordinates : Additive (U ⟶ J.toOver) → index → k
  coordinates_nonzero : ∀ x, coordinates x ≠ 0
  representsPoint : ∀ x, polynomialProjectivePoint (coordinates x) (coordinates_nonzero x) =
    (Additive.toMul x).left ≫ embedding
  quadraticHeight : QuadraticMap ℤ (Additive (U ⟶ J.toOver)) ℝ
  northcott : Northcott quadraticHeight
  height_nonnegative : ∀ x, 0 ≤ quadraticHeight x
  comparisonBound : ℝ
  comparisonBound_nonnegative : 0 ≤ comparisonBound
  height_comparison : ∀ x, letI := finiteIndex
    |quadraticHeight x - Height.logHeight (coordinates x)| ≤ comparisonBound

/-- The projective height associated to the chosen symmetric embedding. -/
def AbelianProjectiveHeightData.pointHeight {J : AbelianVariety k}
    (D : AbelianProjectiveHeightData J) (t : U ⟶ J.toOver) : ℝ :=
  letI := D.finiteIndex
  Height.logHeight (D.coordinates (Additive.ofMul t))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Given a symmetric polynomial embedding, the actual addition and
subtraction maps produce its canonical height data. -/
theorem nonempty_abelianProjectiveHeightData_of_symmetricEmbedding
    (J : AbelianVariety k) {σ : Type u} [Fintype σ] [Nontrivial σ]
    (i : J.toScheme ⟶ P[σ]) [IsClosedImmersion i] (hi : i ≫ pbase[σ] = J.toOver.hom)
    (hSym : LineBundleClass.pullback (ι[J.toOver]).left (LineBundleClass.pullback i (twist[σ])) =
      LineBundleClass.pullback i (twist[σ])) :
    Nonempty (AbelianProjectiveHeightData J) := by
  let emb := abelianSegrePairEmbedding J i hi
  let s := abelianSumDifference J
  have hEmb : IsClosedImmersion emb := isClosedImmersion_abelianSegrePairEmbedding J i hi
  have hClass := abelianSumDifference_pullback_abelianSegrePairEmbedding J i hi hSym
    (segreTwistClassRelation k σ)
  have hPair (x y : Additive (U ⟶ J.toOver)) :
      ∃ q : B ⟶ (J.toOver ⊗ J.toOver).left,
        q ≫ emb = rationalProjectiveSegrePair J i hi x y ∧
        q ≫ (s.left ≫ emb) = rationalProjectiveSegrePair J i hi (x + y) (x - y) := by
    refine ⟨(lift x.toMul y.toMul).left, eval_abelianSegrePairEmbedding J i hi x y, ?_⟩
    rw [← Category.assoc, ← Over.comp_left, lift_comp_abelianSumDifference J x y]
    exact eval_abelianSegrePairEmbedding J i hi (x + y) (x - y)
  obtain ⟨v, hv, hCoords, Q, C, hNorthcott, hNonnegative, hClose⟩ :=
    exists_coordinates_quadraticHeight_of_SegreClassRelation J i hi emb (s.left ≫ emb) hPair hClass
  exact ⟨⟨σ, inferInstance, inferInstance, i, inferInstance, hi, hSym, v, hv, hCoords,
    Q, hNorthcott, hNonnegative, C, (abs_nonneg _).trans (hClose 0), hClose⟩⟩

section Projectivity

variable (J : AbelianVariety k)

local instance projectiveHeightOver : J.toScheme.Over (Spec (.of k)) := ⟨J.toOver.hom⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every projective abelian variety over a number field has the actual
symmetric projective and canonical height data for the Vojta application. -/
theorem nonempty_abelianProjectiveHeightData_of_projective [J.toScheme.IsProjectiveOver k] :
    Nonempty (AbelianProjectiveHeightData J) := by
  obtain ⟨n, i, hi, hi'⟩ :=
    exists_polynomialClosedEmbedding_of_isProjectiveOver (R := k) (X := J.toScheme)
  let σ : Type u := ULift.{u} (Fin (n + 2))
  have hFinite : Fintype σ := inferInstanceAs (Fintype (ULift (Fin (n + 2))))
  have hNontrivial : Nontrivial σ := inferInstanceAs (Nontrivial (ULift (Fin (n + 2))))
  have hiBase : i ≫ pbase[σ] = J.toOver.hom := hi'
  let j := abelianSymmetricPolynomialEmbedding J i hiBase
  have hj : IsClosedImmersion j := isClosedImmersion_abelianSymmetricPolynomialEmbedding J i hiBase
  exact nonempty_abelianProjectiveHeightData_of_symmetricEmbedding J j
    (abelianSymmetricPolynomialEmbedding_over J i hiBase)
    (pullback_inv_abelianSymmetricPolynomialEmbedding J i hiBase (segreTwistClassRelation k σ))

end Projectivity

#print axioms AbelianProjectiveHeightData.pointHeight
#print axioms nonempty_abelianProjectiveHeightData_of_symmetricEmbedding
#print axioms nonempty_abelianProjectiveHeightData_of_projective

end
end GonalityDensity
