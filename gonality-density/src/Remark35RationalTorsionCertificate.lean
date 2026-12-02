import Remark35RationalEquation

/-! Check the normalized 25-torsion identity by an exact integer evaluation. -/

namespace Remark35Rational.PlaneCoordinates
open Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def small_rnum : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, -1, 0, 1],
   [0, 0, 0, 0, 0, 0, -1, 2, -2, 0, -3, 3, 6, 2, -1, -5, -1, 1, 1, 1],
   [0, 0, 0, 0, 0, -2, 3, -3, -5, -3, 6, 2, 1, 1, -1, -2, -3, 1, 1],
   [0, 0, 0, 0, -1, 1, -1, -9, 0, 5, -1, -2, 1, 3, -1, -2],
   [0, 0, 0, 0, 0, 0, -4, 0, 2, 0, -1, 0, 1]⟩
private theorem decode_rnum : decode rnum = decode small_rnum :=
  decode_eq_of_checksEqual _ _ (by decide +kernel)

private def small_rden : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, -1, 3, -2, 2, -8, 0, 6, -1, -3, -6, 0, 2, 1, 1],
   [0, 0, 0, 0, 0, -2, 4, 2, 1, -11, -2, 5, 7, -3, -6, -1, -2, 1, 1],
   [0, 0, 0, 0, -1, 0, 6, 0, -3, -5, 2, 5, 0, 1, -1, -2],
   [0, 0, 0, 0, -1, 2, 1, 0, -1, 0, 0, 0, 1]⟩
private theorem decode_rden : decode rden = decode small_rden :=
  decode_eq_of_checksEqual _ _ (by decide +kernel)

private def small_snum : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, -1, 1, -1, 1, 2],
   [0, -2, 0, -1, 2, 1],
   [-1, -2, 0, 1],
   [-1]⟩
private theorem decode_snum : decode snum = decode small_snum :=
  decode_eq_of_checksEqual _ _ (by decide +kernel)

private def small_sden : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 1, 0, -1],
   [0, 0, -1, 1, 0, 3, 0, -1],
   [0, -2, 0, 1, 3],
   [-1, -2, 1, 1],
   [-1]⟩
private theorem decode_sden : decode sden = decode small_sden :=
  decode_eq_of_checksEqual _ _ (by decide +kernel)

private def compactNumerator : Reduced :=
  small_rnum * (hom3 small_rnum small_rden small_snum small_sden)^3 -
  small_rden * (hom4 small_rnum small_rden small_snum small_sden) *
    (hom₂ small_rnum small_rden small_snum small_sden)^4

private theorem decode_compactNumerator : decode torsionNumerator = decode compactNumerator := by
  simp only [torsionNumerator, compactNumerator, h₂, h₃, h₄, hom₂, hom3, hom4,
    decode_mul, decode_sub, decode_pow, decode_add, decode_neg,
    decode_rnum, decode_rden, decode_snum, decode_sden]

private def boundedNumerator : Bounded :=
  let rn := Bounded.ofReduced small_rnum
  let rd := Bounded.ofReduced small_rden
  let sn := Bounded.ofReduced small_snum
  let sd := Bounded.ofReduced small_sden
  rn * (hom3 rn rd sn sd)^3 - rd * (hom4 rn rd sn sd) * (hom₂ rn rd sn sd)^4

private theorem boundedNumerator_repr : boundedNumerator.representative = compactNumerator := by
  simp only [boundedNumerator, compactNumerator, hom₂, hom3, hom4,
    bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr, bounded_pow_repr,
    ofReduced_representative, bounded_nat_repr 3, bounded_nat_repr 4, bounded_nat_repr 5, bounded_nat_repr 6, bounded_nat_repr 7, bounded_nat_repr 9, bounded_nat_repr 10, bounded_nat_repr 15, bounded_nat_repr 16, bounded_nat_repr 18, bounded_nat_repr 19, bounded_nat_repr 35, bounded_nat_repr 50, bounded_nat_repr 51, bounded_nat_repr 60, bounded_nat_repr 70, bounded_nat_repr 85]

private def base : ℕ := 2^4096

private theorem base_large : boundedNumerator.budget < base := by decide +kernel

private theorem evaluated_zero : (evaluateAt (base : ℤ) compactNumerator).hasNonzeroCoefficient = false := by
  simp only [compactNumerator, hom₂, hom3, hom4, evaluateAt_add, evaluateAt_sub, evaluateAt_neg,
    evaluateAt_mul, evaluateAt_pow, evaluateAt_nat _ 3, evaluateAt_nat _ 4, evaluateAt_nat _ 5, evaluateAt_nat _ 6, evaluateAt_nat _ 7, evaluateAt_nat _ 9, evaluateAt_nat _ 10, evaluateAt_nat _ 15, evaluateAt_nat _ 16, evaluateAt_nat _ 18, evaluateAt_nat _ 19, evaluateAt_nat _ 35, evaluateAt_nat _ 50, evaluateAt_nat _ 51, evaluateAt_nat _ 60, evaluateAt_nat _ 70, evaluateAt_nat _ 85]
  decide +kernel

/-- The normalized rational-function identity giving a 25-torsion point on the generic model. -/
theorem torsionNumerator_zero : decode torsionNumerator = 0 := by
  rw [decode_compactNumerator, ← boundedNumerator_repr]
  exact bounded_decode_eq_zero boundedNumerator base base_large (boundedNumerator_repr.symm ▸ evaluated_zero)

#print axioms torsionNumerator_zero

end Remark35Rational.PlaneCoordinates
