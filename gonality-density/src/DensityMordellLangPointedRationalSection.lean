import DensityMordellLangPointedDescentFactor
import DensityMordellLangRapidTuples

/-! # The common rational tuple during projective descent -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry TopologicalSpace
open MvPolynomial Finset

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace GonalityDensity
universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

/-- The lifted point on a descended factor is still a section over the field. -/
noncomputable def pointedFactorRationalSection {idx : Fin (N+1) ≃ σ} {X : Over S}
    {i : X.left ⟶ Proj G} (x : U ⟶ X) (v : PointedProjectiveFactor idx X i x.left) : U ⟶ v.Y :=
  Over.homMk v.y (by rw [← Over.w v.incl,← Category.assoc,v.lift_point,Over.w x])

omit [NumberField k] in
theorem pointedFactorRationalSection_comp {idx : Fin (N+1) ≃ σ} {X : Over S}
    {i : X.left ⟶ Proj G} (x : U ⟶ X) (v : PointedProjectiveFactor idx X i x.left) :
    pointedFactorRationalSection x v ≫ v.incl = x := Over.OverMorphism.ext v.lift_point

end GonalityDensity

#print axioms GonalityDensity.pointedFactorRationalSection_comp
