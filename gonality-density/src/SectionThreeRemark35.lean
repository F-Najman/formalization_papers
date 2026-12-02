import Remark35DiamondGroup
import Remark35DiamondCusp
import Remark35DiamondDescent

/-! # The rational functions in the second paragraph of Remark 3.5 -/

open AlgebraicGeometry CategoryTheory TauCeti CongruenceSubgroup Theorem12 SectionFive
open scoped IntermediateField

namespace Remark35

/-- Rational gonality of the normalized, proper modular curve X₁(25). -/
theorem gonality_25 : gonality ℚ (SectionFive.curve 25 (by decide)).functionField = 5 :=
  Remark35RationalTower.gonality_25_eq_five Remark35Rational.gonality_curve25_le

/-- The pullback of a degree-five rational function from X₁(25) gives a rational
function of degree D/60 on X₁(25n) for every n ≥ 1. -/
theorem rational_pencil {n : ℕ} (hn : 0 < n) :
    ∃ t : (SectionFive.curve (25*n) (by omega)).functionField, Transcendental ℚ t ∧
      Module.finrank ℚ⟮t⟯ (SectionFive.curve (25*n) (by omega)).functionField * 60 =
        modularIndex (Gamma1 (25*n)) := by
  obtain ⟨t, _, ht, _, hall⟩ := diamond_pencil
  let f := forgetLevel 25 n (by decide) hn
  let : f.IsOver (Spec (.of ℚ)) := ⟨forgetLevel_over (by decide : 4 ≤ 25) hn⟩
  let φ := f.functionFieldAlgHom ℚ
  exact ⟨φ t, fun h ↦ ht ((isAlgebraic_algHom_iff φ φ.injective).mp h), hall n hn⟩

theorem rational_gonality {n : ℕ} (hn : 0 < n) (h6 : ¬ 6 ∣ n) :
    (gonality ℚ (SectionFive.curve (25*n) (by omega)).functionField : ℚ) =
      (modularIndex (Gamma1 (25*n)) : ℚ) / 60 :=
  Remark35RationalTower.gonality_25_mul_eq_index_div_sixty
    Remark35Rational.gonality_curve25_le hn h6

#print axioms gonality_25
#print axioms rational_pencil
#print axioms rational_gonality
end Remark35
