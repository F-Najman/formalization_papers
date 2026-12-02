import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! # The common degree-one twisting line on polynomial projective space -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MvPolynomial TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] (I : Type u)
local notation "H" => MvPolynomial.homogeneousSubmodule I k
local notation "P" => Proj H

theorem polynomialCoord_mem_grade_one (i : I) : MvPolynomial.X i ∈ H 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k i)

theorem iSup_polynomialCoordinateOpens_eq_top : (⨆ i : I, Proj.basicOpen H (MvPolynomial.X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top H MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X I k).le

/-- The invertible degree-one twisting sheaf on polynomial projective space. -/
def polynomialTwistingLine : InvertibleSheaf P :=
  ⟨Proj.twistingSheaf H 1, Proj.isInvertible_twistingSheaf_of_iSup_eq_top MvPolynomial.X
    (polynomialCoord_mem_grade_one k I) (iSup_polynomialCoordinateOpens_eq_top k I) 1⟩

end
end GonalityDensity
