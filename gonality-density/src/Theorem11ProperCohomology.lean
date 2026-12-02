import Theorem11Leray
import Theorem11Chow

/-! # Finiteness of first cohomology on the original proper model -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Scheme.Modules

namespace Theorem11
noncomputable section

universe u

/-- Vector bundles on a proper normal integral scheme over a Noetherian ring
have finite first cohomology. -/
theorem finite_h1_of_proper_normal (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [IsIntegral X] [IsNormalScheme X] (E : FiniteLocallyFreeSheaf X) :
    Module.Finite R (Cohomology E.obj 1) := by
  obtain ⟨Y, _, _, _, q, _, hbir, hprop, hbase⟩ :=
    exists_integral_projective_birational (X ↘ Spec (.of R))
  have : q.IsOver (Spec (.of R)) := ⟨hbase.symm⟩
  let F := (FiniteLocallyFreeSheaf.pullback q).obj E
  have := finite_h1_pushforward_of_projective q R F.obj
  exact Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R
    (vectorBundleIsoPushforwardPullback q E) 1).symm

/-- Cohomological finiteness for the smooth proper model used in Theorem 1.1. -/
theorem finite_h1_goodModel {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
    (E : FiniteLocallyFreeSheaf X) : Module.Finite R (Cohomology E.obj 1) := by
  let f := X ↘ Spec (.of R)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsRegular X := (regular_surface_of_goodModel f).1
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f
  exact finite_h1_of_proper_normal R E

#print axioms finite_h1_of_proper_normal
#print axioms finite_h1_goodModel

end
end Theorem11
