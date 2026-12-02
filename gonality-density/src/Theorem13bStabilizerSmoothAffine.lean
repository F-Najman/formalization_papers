import Theorem13bStabilizerSmoothAffineAux
import Theorem13bLocalEtaleDisk

/-! # The finite affine quotient of a smooth relative curve has regular special fibre -/
open TauCeti AlgebraicGeometry PowerSeries IsLocalRing
open scoped TensorProduct PowerSeries Pointwise

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {R A S G : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (ResidueField R)] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
  [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G R S] [SMulCommClass G A S]
  [Algebra.IsInvariant A S G] [FaithfulSMul A S]
  [Algebra.FiniteType R A] [Algebra.FiniteType R S]
  [SmoothOfRelativeDimension 1 (Spec.algebraMap R S)]

include S G

/-- A closed stalk of the quotient special fibre is regular, including in characteristics
dividing the order of the finite group. -/
theorem invariant_fibre_localization_regular_of_smooth_affine
    (p : Ideal A) [p.IsMaximal] (hp : p.comap (algebraMap R A) = maximalIdeal R)
    {r : R} (hr : Irreducible r) :
    IsRegularLocalRing (Localization.AtPrime p ⧸
      Ideal.span {algebraMap A (Localization.AtPrime p) (algebraMap R A r)}) :=
  invariant_fibre_localization_regular_of_etale_disks (S := S) (G := G)
    (by intro m _ h; exact exists_complete_disk_after_etale m h) p hp hr

#print axioms invariant_fibre_localization_regular_of_smooth_affine
end
end Theorem13
