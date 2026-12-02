import Theorem13bCriterionDimension
import Theorem13bGoodReduction

/-! # The general subgroup density inequality from closed-point regularity -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open SectionFive.GoodPrime
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
local notation "R" => DVR p
local notation "κ" => ResidueField (DVR p)
local notation "f" => arithmeticXGStructure N p G hg hl
local notation "b" => Spec.algebraMap R κ

include hd in
/-- The arithmetic quotient satisfies the density bound if its closed fibre is smooth. -/
theorem density_bound_of_arithmeticXG_closed_smooth [Smooth (pullback.snd f b)]
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  have := arithmeticXG_smoothOfRelativeDimension_of_closed_smooth N p G hg hl hd
  exact density_bound_of_arithmeticXG_smooth N p G hg hl hd hs d hinf

include hd in
/-- Regularity at the closed points of the closed fibre suffices for the density bound. -/
theorem density_bound_of_arithmeticXG_closed_regular
    (h : ∀ x : (pullback f b : Scheme), IsClosed ({x} : Set _) →
      IsRegularLocalRing ((pullback f b : Scheme).presheaf.stalk x))
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  have := arithmeticXG_closed_smooth_of_closed_regular N p G hg hl h
  exact density_bound_of_arithmeticXG_closed_smooth N p G hg hl hd hs d hinf

#print axioms density_bound_of_arithmeticXG_closed_smooth
#print axioms density_bound_of_arithmeticXG_closed_regular
end
end Theorem13
