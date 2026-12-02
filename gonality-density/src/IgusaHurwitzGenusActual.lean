import IgusaHurwitzGenusGonality
import IgusaRefinementInterior

/-! # The genus formula and the first strict upper bounds on the actual tame components -/

open TauCeti IgusaMarkedTower IgusaGonality IgusaAuxiliaryDescent

namespace IgusaAllTame

noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p]

theorem finiteJDifferentZero : FiniteJDifferentZero K p := by
  intro M N _ _ T hNM hn h3 P hP
  exact refinement_differentExponent_at_j_regular T hNM hn h3 P hP

/-- The selected component of the smooth full-level modular scheme has the principal
modular genus in every characteristic prime to the level. -/
theorem tame_genus_formula (T : Mark K p N) :
    12 * genus K T.base.functionField + 6 * principalCuspCount N = 12 + principalIndex N :=
  tame_genus_formula_of_interior_unramified T finiteJDifferentZero

/-- The strict gonality bound at level six, on the actual selected component. -/
theorem tame_strict_upper_six (T : Mark K p 6) :
    24 * gonality K T.base.functionField < principalIndex 6 :=
  tame_strict_upper_six_of_interior_unramified T finiteJDifferentZero

/-- The strict gonality bound at level seven, on the actual selected component. -/
theorem tame_strict_upper_seven (T : Mark K p 7) :
    24 * gonality K T.base.functionField < principalIndex 7 :=
  tame_strict_upper_seven_of_interior_unramified T finiteJDifferentZero

/-- The strict gonality bound at level eleven, on the actual selected component. -/
theorem tame_strict_upper_eleven (T : Mark K p 11) :
    24 * gonality K T.base.functionField < principalIndex 11 :=
  tame_strict_upper_eleven_of_interior_unramified T finiteJDifferentZero

#print axioms tame_genus_formula
#print axioms tame_strict_upper_six
#print axioms tame_strict_upper_seven
#print axioms tame_strict_upper_eleven

end

end IgusaAllTame
