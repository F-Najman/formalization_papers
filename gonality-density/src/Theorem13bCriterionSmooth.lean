import Theorem13bClosedFibre
import Theorem13bCuspSmoothCriterion

/-! # Smoothness over a local base from smoothness on the closed fibre -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open SectionFive.GoodPrime
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)
local notation "R" => DVR p
local notation "κ" => ResidueField (DVR p)
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "b" => Spec.algebraMap R κ

/-- Smoothness of the arithmetic quotient can be tested on its closed fibre. -/
theorem arithmeticXG_smooth_of_closed_smooth [Smooth (pullback.snd f b)] : Smooth f := by
  have : IsProper f := arithmeticXG_proper N p G hg hl
  have : Flat f := arithmeticXG_flat N p G hg hl
  exact smooth_of_residueField_pullback f

/-- Regularity at closed points of the closed fibre suffices for its smoothness. -/
theorem arithmeticXG_closed_smooth_of_closed_regular
    (h : ∀ x : (pullback f b : Scheme), IsClosed ({x} : Set _) →
      IsRegularLocalRing ((pullback f b : Scheme).presheaf.stalk x)) :
    Smooth (pullback.snd f b) := by
  let s := pullback.snd f b
  have : IsProper f := arithmeticXG_proper N p G hg hl
  have : IsProper s := inferInstanceAs (IsProper (pullback.snd f b))
  have : Finite κ := Finite.of_equiv (ZMod p) (residueFieldIso p).symm.toEquiv
  have : JacobsonSpace (pullback f b : Scheme) := LocallyOfFiniteType.jacobsonSpace s
  exact s.smooth_of_closedPoints_subset_smoothLocus fun x hx ↦ by
    have := h x hx
    exact s.mem_smoothLocus_of_isRegularLocalRing_stalk

#print axioms arithmeticXG_smooth_of_closed_smooth
#print axioms arithmeticXG_closed_smooth_of_closed_regular
end
end Theorem13
