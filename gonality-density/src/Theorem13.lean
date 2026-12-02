import Theorem13a
import Theorem13bAllLevels
import Theorem13bCompactInvariantArithmetic
import Theorem13bRational
import Theorem13bSmall
import SporadicCompactification

/-! # The density bounds for modular curves in Theorem 1.3

Part (a) is `Theorem13.theorem13a`. Part (b) uses the rational compactified
coarse modular curve `paperXG` at each positive level. The conclusion says
that every degree with infinitely many closed points meets the stated bound.
-/

open AlgebraicGeometry CategoryTheory
open scoped MatrixGroups
namespace Theorem13
noncomputable section

/-- At fine auxiliary level the rational coarse open and its projective
compactification have the same density degrees. -/
theorem density_bound_of_rationalXG (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hl : 4 ≤ N) (hg : ¬ ℓ ∣ N)
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (rationalXGStructure N G hl) d).Infinite) :
    ((ℓ : ℚ) - 1) * G.index / (12 * ((ℓ : ℚ) + 1)^2) ≤ (d : ℚ) := by
  let s := rationalXGStructure N G hl
  let i := rationalXGOpen N G hl
  have := LocallyOfFiniteType.jacobsonSpace s
  have H := SporadicCompactification.finite_closedPoints_degree_iff s i
    (rationalXGOpen_finite_boundary N G hl) (· = d)
  change (SporadicLifts.pointsOfDegree s d).Finite ↔ (SporadicLifts.pointsOfDegree (i ≫ s) d).Finite at H
  have he : i ≫ s = rationalCoarseStructure N G hl := rationalXGOpen_over N G hl
  rw [he] at H
  have := arithmeticXG_special_smooth N ℓ G hg hl
  exact density_bound_of_rationalCoarseOpen N ℓ G hg hl hd hs d (fun h ↦ hinf (H.mpr h))

/-- Theorem 1.3(b) at every positive level and every prime away from the level. -/
theorem theorem13b (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hg : ¬ ℓ ∣ N)
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (paperXGStructure N G) d).Infinite) :
    ((ℓ : ℚ) - 1) * G.index / (12 * ((ℓ : ℚ) + 1)^2) ≤ (d : ℚ) := by
  by_cases hl : 4 ≤ N
  · change (SporadicLifts.pointsOfDegree (paperXGOver N G).hom d).Infinite at hinf
    rw [paperXGOver_eq_of_four_le N G hl] at hinf
    exact density_bound_of_rationalXG N ℓ G hl hg hs hd d hinf
  · exact density_bound_through_six (by omega) G hs hd (paperXGStructure N G) hinf

#print axioms theorem13a
#print axioms theorem13b
end
end Theorem13
