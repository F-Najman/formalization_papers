import Paper63DensityUpper
import Theorem11

/-! # The agreement-point inequality for the minimum density degree itself -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open Theorem11

namespace Paper63
noncomputable section

/-- On a curve over an infinite field, a closed point is sporadic precisely when
its residue degree is strictly below δ. -/
theorem sporadic_iff_degree_lt_minimum {k : Type*} [Field k] [Infinite k] {C : Scheme}
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (x : C) (hx : IsClosed ({x} : Set C)) :
    SporadicLifts.IsSporadic c x ↔ c.residueDegree x < minimumDensityDegree c :=
  isSporadic_iff_degree_lt c (densityDegrees_nonempty c) x hx

variable (p : ℕ) [Fact p.Prime] (e : ℕ)
local notation "R" => SectionFive.GoodPrime.DVR p
local notation "Ω" => AlgebraicClosure (ResidueField R)

/-- Theorem 1.1 in the notation of the paper, with δ realized as the least positive
residue degree occurring infinitely often on the generic curve. -/
theorem theorem11_densityDegree {X : Scheme} (f : X ⟶ Spec (.of R))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] (he : 0 < e)
    (T : Finset {x : Spec (.of Ω) ⟶ primeGeometricFibre p f //
      x ≫ primeGeometricStructure p f = 𝟙 _})
    (τ : primeGeometricFibre p f ≅ primeGeometricFibre p f)
    (hτ : τ.hom ≫ primeGeometricStructure p f = primeGeometricStructure p f)
    (hAgree : ∀ x ∈ T, x.val ≫ τ.hom = x.val ≫ primeFrobenius p e f) :
    (T.card : ℝ) / (Real.sqrt (p ^ e : ℕ) + 1)^2 ≤
      minimumDensityDegree (pullback.fst (Spec.algebraMap R ℚ) f) :=
  Theorem11.theorem11 p e f he T τ hτ hAgree _ (isLeast_minimumDensityDegree _).1.2

end
end Paper63

#print axioms Paper63.sporadic_iff_degree_lt_minimum
#print axioms Paper63.theorem11_densityDegree
