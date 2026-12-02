import Remark35RationalComparison
import Remark35RationalParameters
import Remark35RationalTateModel

/-! # The rational upper bound at level 25 in Remark 3.5

The degree-five projection of the explicit plane quintic gives an upper bound on the gonality
of the modular field. The model's generic Tate point has exact order 25, and its two coefficients
cannot both be algebraic over the rationals. This gives a finite extension of the modular field,
which suffices for the bound by gonality descent along finite extensions.
-/

open TauCeti AlgebraicGeometry

namespace Remark35Rational

noncomputable section

local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance : Algebra ℚ PlaneField := AdjoinRoot.instAlgebra polynomial

/-- The arithmetic modular curve `X₁(25)` has a rational function of degree at most five. -/
theorem gonality_curve25_le : gonality ℚ (SectionFive.curve 25 (by decide)).functionField ≤ 5 :=
  gonality_curve25_le_of_marking _ _ PlaneCoordinates.model_marking_exactOrder
    (PlaneCoordinates.not_both_algebraic (r := PlaneCoordinates.r) (s := PlaneCoordinates.s) rfl rfl)

#print axioms gonality_curve25_le

end
end Remark35Rational
