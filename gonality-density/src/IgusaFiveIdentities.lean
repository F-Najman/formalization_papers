import IgusaFiveTate

/-! # Polynomial identities for a second level-five point

The coordinates are the product formulas of Patrick Morton, *Product formulas for the
5-division points on the Tate normal form and the Rogers–Ramanujan continued fraction*,
Theorem 2.1, written as `x = b*r` and `y = x²*w`. The proofs use only the integral
cyclotomic identities, so apply equally in characteristics two and three. The coefficients in
the three `linear_combination` steps are the exact polynomial quotients obtained after clearing
denominators and dividing by the indicated quadratic or cyclotomic polynomial. Lean verifies
each identity by ring normalization.

See <https://arxiv.org/abs/1612.06268>.
-/

namespace IgusaLevelFive

section Identities

variable {R : Type*} [CommRing R]

def parameterNumerator (s u : R) : R := (-8 - 5*s)*u^5 + 5*s - 3

def parameterDenominator (u : R) : R := u^5 + 1

def ratioNumerator (s u : R) : R := s*(u^2 - (1+s)*u + 1)

def doubleRatioNumerator (s u : R) : R := s*(u^2 + s*u + 1)

def ratioDenominator (s u : R) : R := (u+1)*(u+s-1)

def ordinateNumerator (z u : R) : R := -(z^2+z^3)*(u+1)*(u+z^3)

def ordinateDenominator (z u : R) : R := (u+z^4)*(u-z^3*(1+z)^2)

/-- The two homogeneous polynomials in the doubling formula for `x/b`. -/
def doubleNumerator (B D U V : R) : R :=
  B*U^4*D-(B+D)*D*U^2*V^2-2*D^2*U*V^3-D^2*V^4

def doubleDenominator (B D U V : R) : R :=
  4*B*D*U^3+(B^2+6*B*D+D^2)*U^2*V+2*(B+D)*D*U*V^2+D^2*V^3

set_option maxHeartbeats 4000000 in
/-- Homogeneous duplication from the first explicit abscissa. -/
theorem first_double_identity (s u : R) (h : s^2+s-1=0) :
    let B := parameterNumerator s u
    let D := parameterDenominator u
    let U := ratioNumerator s u
    let V := ratioDenominator s u
    doubleNumerator B D U V = doubleRatioNumerator s u * doubleDenominator B D U V := by
  dsimp [parameterNumerator, parameterDenominator, ratioNumerator, doubleRatioNumerator,
    ratioDenominator, doubleNumerator, doubleDenominator]
  linear_combination (
    ((((((-50) * u^1 + (-25)) * u^4 + (50)) * u^1 + (50)) * u^5 + (-25)) * u^3) * s^7
    + (((((((((((60) * u^1 + (-145)) * u^1 + (35)) * u^1 + (25)) * u^3 + (-5)) * u^2 + (-50)) * u^2 +
      (-60)) * u^1 + (40)) * u^1 + (-35)) * u^1 + (25)) * u^2) * s^6
    + ((((((((((((((((20) * u^1 + (131)) * u^1 + (-230)) * u^1 + (204)) * u^1 + (-10)) * u^1 + (-75)) * u^1
      + (182)) * u^1 + (-105)) * u^1 + (48)) * u^2 + (30)) * u^1 + (-49)) * u^1 + (100)) * u^1 + (19)) *
      u^1 + (10)) * u^1 + (25)) * u^1) * s^5
    + ((((((((((((((((((-20) * u^1 + (57)) * u^1 + (1)) * u^1 + (-199)) * u^1 + (149)) * u^1 + (-63)) * u^1
      + (-121)) * u^1 + (207)) * u^1 + (-273)) * u^1 + (48)) * u^1 + (-21)) * u^1 + (-73)) * u^1 + (81)) *
      u^1 + (-74)) * u^1 + (24)) * u^1 + (-53)) * u^1 + (5)) * u^1 + (-25)) * s^4
    + ((((((((((((((((((-10) * u^1 + (-2)) * u^1 + (52)) * u^1 + (-95)) * u^1 + (46)) * u^1 + (5)) * u^1 +
      (-12)) * u^1 + (26)) * u^1 + (-40)) * u^1 + (12)) * u^2 + (37)) * u^1 + (-44)) * u^1 + (50)) * u^1 +
      (-34)) * u^1 + (10)) * u^1 + (22)) * u^1 + (-43)) * u^1 + (20)) * s^3
    + (((((((((((((((((((-16) * u^1 + (38)) * u^1 + (-8)) * u^1 + (-34)) * u^1 + (53)) * u^1 + (-63)) * u^1
      + (38)) * u^1 + (31)) * u^1 + (-59)) * u^1 + (66)) * u^1 + (-73)) * u^1 + (-13)) * u^1 + (61)) * u^1
      + (-21)) * u^1 + (13)) * u^1 + (-26)) * u^1 + (-13)) * u^1 + (22)) * u^1 + (4)) * s^2
    + (((((((((((((((((((4) * u^1 + (2)) * u^1 + (-6)) * u^1 + (-6)) * u^1 + (-6)) * u^1 + (14)) * u^1 +
      (18)) * u^1 + (-14)) * u^1 + (-18)) * u^1 + (-12)) * u^1 + (16)) * u^1 + (30)) * u^1 + (-10)) * u^1 +
      (-18)) * u^1 + (-6)) * u^1 + (6)) * u^1 + (14)) * u^1 + (-2)) * u^1 + (-6)) * s^1
    + (((((((((((((((1) * u^2 + (-4)) * u^2 + (6)) * u^1 + (2)) * u^1 + (-4)) * u^1 + (-8)) * u^1 + (1)) *
      u^1 + (12)) * u^1 + (1)) * u^1 + (-8)) * u^1 + (-4)) * u^1 + (2)) * u^1 + (6)) * u^2 + (-4)) * u^2 +
      (1)) * s^0) * h

set_option maxHeartbeats 4000000 in
/-- Homogeneous duplication from the second explicit abscissa. -/
theorem second_double_identity (s u : R) (h : s^2+s-1=0) :
    let B := parameterNumerator s u
    let D := parameterDenominator u
    let U := doubleRatioNumerator s u
    let V := ratioDenominator s u
    doubleNumerator B D U V = ratioNumerator s u * doubleDenominator B D U V := by
  dsimp [parameterNumerator, parameterDenominator, doubleRatioNumerator, ratioNumerator,
    ratioDenominator, doubleNumerator, doubleDenominator]
  linear_combination (
    ((((((25) * u^4 + (-50)) * u^1 + (-50)) * u^4 + (50)) * u^1 + (25)) * u^3) * s^7
    + (((((((((((((-10) * u^1 + (40)) * u^1 + (-10)) * u^1 + (25)) * u^2 + (-100)) * u^1 + (-155)) * u^1 +
      (-50)) * u^1 + (-50)) * u^2 + (110)) * u^1 + (5)) * u^1 + (60)) * u^1 + (25)) * u^2) * s^6
    + ((((((((((((((((-30) * u^1 + (4)) * u^1 + (-20)) * u^1 + (-89)) * u^1 + (-10)) * u^1 + (-25)) * u^1 +
      (-232)) * u^1 + (-55)) * u^1 + (-148)) * u^2 + (80)) * u^1 + (-36)) * u^1 + (90)) * u^1 + (-34)) *
      u^1 + (10)) * u^1 + (-25)) * u^1) * s^5
    + ((((((((((((((((((-30) * u^1 + (-28)) * u^1 + (9)) * u^1 + (-154)) * u^1 + (6)) * u^1 + (-43)) * u^1
      + (-136)) * u^1 + (-7)) * u^1 + (-223)) * u^1 + (-18)) * u^1 + (-11)) * u^1 + (12)) * u^1 + (9)) *
      u^1 + (-44)) * u^1 + (-24)) * u^1 + (-73)) * u^1 + (20)) * u^1 + (-25)) * s^4
    + (((((((((((((((((((-10) * u^1 + (-33)) * u^1 + (42)) * u^1 + (-40)) * u^1 + (-4)) * u^1 + (20)) * u^1
      + (-14)) * u^1 + (12)) * u^1 + (-20)) * u^1 + (-48)) * u^1 + (40)) * u^1 + (66)) * u^1 + (-32)) * u^1
      + (40)) * u^1 + (-44)) * u^1 + (10)) * u^1 + (22)) * u^1 + (-27)) * u^1 + (20)) * s^3
    + (((((((((((((((((((-16) * u^1 + (27)) * u^1 + (2)) * u^1 + (-26)) * u^1 + (33)) * u^1 + (-46)) * u^1
      + (36)) * u^1 + (32)) * u^1 + (-53)) * u^1 + (36)) * u^1 + (-49)) * u^1 + (1)) * u^1 + (48)) * u^1 +
      (-23)) * u^1 + (3)) * u^1 + (-19)) * u^1 + (-8)) * u^1 + (18)) * u^1 + (4)) * s^2
    + (((((((((((((((((((4) * u^1 + (3)) * u^1 + (-6)) * u^1 + (-9)) * u^1 + (-6)) * u^1 + (17)) * u^1 +
      (20)) * u^1 + (-15)) * u^1 + (-24)) * u^1 + (-12)) * u^1 + (22)) * u^1 + (31)) * u^1 + (-12)) * u^1 +
      (-21)) * u^1 + (-6)) * u^1 + (9)) * u^1 + (14)) * u^1 + (-3)) * u^1 + (-6)) * s^1
    + (((((((((((((((1) * u^2 + (-4)) * u^2 + (6)) * u^1 + (2)) * u^1 + (-4)) * u^1 + (-8)) * u^1 + (1)) *
      u^1 + (12)) * u^1 + (1)) * u^1 + (-8)) * u^1 + (-4)) * u^1 + (2)) * u^1 + (6)) * u^2 + (-4)) * u^2 +
      (1)) * s^0) * h

set_option maxHeartbeats 8000000 in
/-- The homogeneous curve equation for the explicit abscissa and ordinate. -/
theorem ordinate_identity (z u : R) (h : z^4+z^3+z^2+z+1=0) :
    let s := z^2+z^3
    let B := parameterNumerator s u
    let D := parameterDenominator u
    let U := ratioNumerator s u
    let V := ratioDenominator s u
    let A := ordinateNumerator z u
    let C := ordinateDenominator z u
    B*U^2*A^2 + (D+B)*U*A*V*C + D*A*V^2*C = D*U*V*C^2 + D*V^2*C^2 := by
  dsimp [parameterNumerator, parameterDenominator, ratioNumerator, ratioDenominator,
    ordinateNumerator, ordinateDenominator]
  linear_combination (
    (((((((((-5) * u^1 + (-5)) * u^1 + (6)) * u^1 + (6)) * u^2 + (5)) * u^1 + (5)) * u^1 + (-4)) * u^1 + (-4)) * u^1) * z^23
    + (((((((((-30) * u^1 + (-30)) * u^1 + (36)) * u^1 + (36)) * u^2 + (30)) * u^1 + (30)) * u^1 + (-24)) *
      u^1 + (-24)) * u^1) * z^22
    + (((((((((-70) * u^1 + (-70)) * u^1 + (84)) * u^1 + (84)) * u^2 + (70)) * u^1 + (70)) * u^1 + (-56)) *
      u^1 + (-56)) * u^1) * z^21
    + ((((((((((-83) * u^1 + (-79)) * u^1 + (99)) * u^1 + (88)) * u^1 + (-7)) * u^1 + (72)) * u^1 + (66)) *
      u^1 + (-66)) * u^1 + (-57)) * u^1 + (3)) * z^20
    + (((((((((((-10) * u^1 + (-75)) * u^1 + (-33)) * u^1 + (87)) * u^1 + (20)) * u^1 + (-25)) * u^1 +
      (20)) * u^1 + (-28)) * u^1 + (-58)) * u^1 + (-5)) * u^1 + (15)) * z^19
    + (((((((((((-50) * u^1 + (-102)) * u^1 + (44)) * u^1 + (117)) * u^1 + (-42)) * u^1 + (-13)) * u^1 +
      (3)) * u^1 + (-141)) * u^1 + (-78)) * u^1 + (43)) * u^1 + (27)) * z^18
    + ((((((((((((10) * u^1 + (-85)) * u^1 + (-125)) * u^1 + (123)) * u^1 + (164)) * u^1 + (-37)) * u^1 +
      (47)) * u^1 + (55)) * u^1 + (-152)) * u^1 + (-91)) * u^1 + (38)) * u^1 + (17)) * z^17
    + ((((((((((((50) * u^1 + (-41)) * u^1 + (-83)) * u^1 + (170)) * u^1 + (157)) * u^1 + (-32)) * u^1 +
      (42)) * u^1 + (52)) * u^1 + (-75)) * u^1 + (-28)) * u^1 + (23)) * u^1 + (-7)) * z^16
    + ((((((((((((85) * u^1 + (26)) * u^1 + (-27)) * u^1 + (153)) * u^1 + (75)) * u^1 + (-90)) * u^1 +
      (-73)) * u^1 + (-62)) * u^1 + (-27)) * u^1 + (55)) * u^1 + (35)) * u^1 + (-14)) * z^15
    + ((((((((((((51) * u^1 + (14)) * u^1 + (8)) * u^1 + (86)) * u^1 + (-49)) * u^1 + (-123)) * u^1 +
      (-115)) * u^1 + (-132)) * u^1 + (-14)) * u^1 + (71)) * u^1 + (31)) * u^1 + (-4)) * z^14
    + (((((((((((((10) * u^1 + (14)) * u^1 + (-18)) * u^1 + (26)) * u^1 + (49)) * u^1 + (-85)) * u^1 +
      (-55)) * u^1 + (9)) * u^1 + (-39)) * u^1 + (34)) * u^1 + (45)) * u^1 + (-4)) * u^1 + (2)) * z^13
    + (((((((((((((40) * u^1 + (42)) * u^1 + (-16)) * u^1 + (22)) * u^1 + (57)) * u^1 + (-16)) * u^1 +
      (30)) * u^1 + (120)) * u^1 + (87)) * u^1 + (72)) * u^1 + (19)) * u^1 + (-22)) * u^1 + (1)) * z^12
    + ((((((((((((((-5) * u^1 + (50)) * u^1 + (40)) * u^1 + (-31)) * u^1 + (15)) * u^1 + (26)) * u^1 + (9))
      * u^1 + (44)) * u^1 + (79)) * u^1 + (75)) * u^1 + (31)) * u^1 + (-6)) * u^1 + (-11)) * u^1) * z^11
    + (((((((((((((-20) * u^1 + (11)) * u^1 + (-10)) * u^1 + (-70)) * u^1 + (-4)) * u^1 + (-8)) * u^1 +
      (-22)) * u^1 + (5)) * u^1 + (-10)) * u^1 + (-14)) * u^1 + (-28)) * u^1 + (-18)) * u^2) * z^10
    + ((((((((((((((-25) * u^1 + (-17)) * u^1 + (-21)) * u^1 + (-72)) * u^1 + (-21)) * u^1 + (11)) * u^1 +
      (-21)) * u^1 + (-19)) * u^1 + (-27)) * u^1 + (-36)) * u^1 + (-29)) * u^1 + (-9)) * u^1 + (2)) * u^1)
      * z^9
    + ((((((((((((((-8) * u^1 + (-8)) * u^1 + (-7)) * u^1 + (-16)) * u^1 + (6)) * u^1 + (12)) * u^1 + (-2))
      * u^1 + (-1)) * u^1 + (-11)) * u^1 + (-4)) * u^1 + (5)) * u^1 + (1)) * u^1 + (1)) * u^1) * z^8
    + (((((((((((((1) * u^1 + (1)) * u^1 + (4)) * u^1 + (19)) * u^1 + (24)) * u^1 + (-3)) * u^1 + (3)) *
      u^1 + (19)) * u^1 + (-6)) * u^1 + (4)) * u^1 + (16)) * u^1 + (2)) * u^2) * z^7
    + ((((((((((((-1) * u^1 + (3)) * u^1 + (7)) * u^1 + (12)) * u^1 + (8)) * u^1 + (-7)) * u^1 + (3)) * u^1
      + (12)) * u^1 + (2)) * u^1 + (-2)) * u^1 + (-1)) * u^3) * z^6
    + ((((((((((6) * u^2 + (-8)) * u^1 + (8)) * u^1 + (-1)) * u^1 + (-10)) * u^2 + (-3)) * u^1 + (3)) * u^1
      + (-1)) * u^1 + (-6)) * u^3) * z^5
    + (((((((9) * u^2 + (-12)) * u^1 + (1)) * u^4 + (-7)) * u^1 + (-4)) * u^2 + (1)) * u^3) * z^4
    + (((((((2) * u^2 + (-4)) * u^2 + (2)) * u^1 + (2)) * u^2 + (-4)) * u^2 + (2)) * u^3) * z^3
    + ((((((((((-2) * u^1 + (-2)) * u^2 + (3)) * u^1 + (2)) * u^1 + (-3)) * u^1 + (-2)) * u^2 + (3)) * u^1
      + (2)) * u^1 + (-1)) * u^3) * z^2
    + (((((((1) * u^2 + (-2)) * u^2 + (1)) * u^1 + (1)) * u^2 + (-2)) * u^2 + (1)) * u^4) * z^1
    + (((((((-1) * u^2 + (2)) * u^2 + (-1)) * u^1 + (-1)) * u^2 + (2)) * u^2 + (-1)) * u^4) * z^0) * h

end Identities
end IgusaLevelFive
