import Remark35RationalTateModel

/-! Exact coefficient identities for the degree-five plane model's diamond action.
The point marking is multiplied by six. All coordinate witnesses are checked in the kernel.
-/

open Polynomial WeierstrassCurve TauCeti
open scoped Polynomial IntermediateField

namespace Remark35Rational.PlaneCoordinates
open Certificate

noncomputable section

set_option linter.unusedSimpArgs false

def aScaled : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 5, -9, 4, 5, -5, 0, 2, -9, 1, 5, 0, 5, 5, 2, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4, -6, 4, 0, -5, 6, -4, 10, -5, -23, -2, -4, 5, 17, 16, 14, 10, 5, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 1, 7, -6, 4, -13, 4, 24, 5, -17, -12, 5, -25, -20, 10, 2, 1, 10, 7, 2, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 2, -6, 5, 3, 1, 1, -16, 2, 31, 13, -22, -6, -1, -27, -15, -2, -8, -6, -1, -1, -1],
   [0, 0, 0, 0, 0, 0, 0, 1, -3, 3, 0, 1, 1, -4, -4, 10, 10, -5, -3, -4, -10, -7, -3, -2, -1]⟩
def bScaled : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 3, -2, 0, -6, 3, 11, 5, -16, -33, -12, 11, 43, -22, -89, -138, -134, -59, 104, 236, 300, 319, 274, 195, 122, 69, 31, 12, 4, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, -4, 7, -9, 11, -5, -1, -3, -12, 18, 41, 24, -46, -74, -53, 86, 210, 53, -239, -566, -783, -650, -146, 435, 944, 1233, 1232, 1033, 750, 474, 261, 127, 52, 18, 5, 1],
   [0, 0, 0, 0, -1, 4, -3, -4, 0, 0, 36, -21, -38, -33, 50, 118, 74, -70, -152, -24, 211, 431, 435, 263, -223, -802, -1090, -1093, -929, -500, 3, 306, 463, 503, 415, 281, 174, 93, 40, 15, 5, 1],
   [0, 0, 0, -2, 7, -6, 1, -17, 15, 39, -2, -67, -70, 54, 172, 135, -71, -239, -112, 269, 563, 661, 512, -44, -671, -1021, -1195, -1232, -1037, -778, -574, -383, -224, -127, -68, -29, -11, -4, -1],
   [0, 0, -1, 3, -2, 1, -10, 6, 16, 9, -28, -40, 5, 70, 80, 5, -104, -112, 46, 213, 322, 304, 85, -228, -453, -566, -567, -458, -313, -190, -100, -43, -16, -5, -1]⟩
def xScaled : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -3, -1, 9, 8, -18, 8, 35, -31, 29, 33, -32, -28, -27, -54, -47, -27, -23, -13, -5, -2, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 5, -5, -1, -4, 21, -53, 57, 23, -100, 84, 29, -32, 147, 89, 6, -17, -112, -180, -178, -164, -128, -79, -47, -23, -9, -3, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -4, -1, 11, 1, -42, 14, 13, -3, -42, -33, 40, -109, -56, 235, 90, 65, 235, 95, -34, -4, -48, -96, -63, -42, -34, -17, -6, -3, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -7, 2, 8, 8, -33, -38, 53, 24, -118, 20, 18, -216, -8, 187, 56, 143, 248, 147, 102, 112, 65, 30, 25, 13, 4, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 1, 2, 3, 1, -36, 20, 30, -50, 3, 9, -83, -21, 47, 39, 71, 97, 72, 49, 36, 18, 7, 3, 1]⟩
def yScaled : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 2, -2, 12, -3, -21, -19, 25, 75, 33, -96, -170, 4, 249, 568, 374, -157, -80, 179, 1129, 2754, 3179, 2114, 105, -3051, -6230, -8144, -8765, -8212, -6690, -4859, -3212, -1902, -1005, -481, -205, -74, -23, -6, -1],
   [0, 0, 0, 0, 0, -1, 4, -7, 11, -19, 15, -3, 9, 20, -37, -60, -39, 109, 197, 128, -591, -603, -437, 353, 1891, 710, -1093, -1884, -2033, 2310, 9815, 15216, 16724, 12214, 1138, -12422, -24458, -32371, -34580, -31709, -25794, -18818, -12382, -7395, -3999, -1947, -851, -330, -110, -31, -7, -1],
   [0, 0, 1, -4, 3, 2, 8, -2, -57, 21, 63, 120, -79, -318, -194, 343, 630, 391, -913, -1842, -1297, 40, 1435, 608, -2235, -6542, -10332, -7945, -601, 8763, 20376, 28600, 28973, 24267, 15760, 4740, -4505, -10092, -12575, -12196, -9876, -7098, -4601, -2647, -1364, -639, -263, -92, -28, -7, -1],
   [0, 2, -7, 6, -5, 31, -19, -59, -29, 108, 216, -51, -465, -425, 346, 1068, 737, -854, -2563, -2389, 192, 1883, 1229, -1781, -8796, -14419, -12929, -6897, 3245, 16930, 27850, 33490, 35335, 32990, 27411, 21221, 15406, 10273, 6404, 3783, 2053, 1017, 471, 197, 70, 22, 6, 1],
   [1, -3, 2, -3, 16, -6, -23, -30, 40, 109, 25, -186, -255, 23, 488, 472, -53, -1013, -1421, -280, 814, 1137, 380, -2727, -6036, -6713, -4809, -313, 6082, 11685, 14901, 15668, 14151, 11161, 7895, 5047, 2885, 1480, 685, 279, 97, 29, 7, 1]⟩
def scaleDen : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 5, -10, 7, 4, -8, 1, 2, 0, 0, 1],
   [],
   [],
   [],
   []⟩
def wImageNum : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, 1, -2, 1, 1, -1, 0, 1, 1, -1, -2, -1],
   [0, 0, 0, -1, 2, 2, -4, -3, 3, 4, -3, -3, 4, 2, -2, -1],
   [0, 0, -2, 2, 5, -1, -11, -1, 11, -1, -5, 2, 2],
   [0, -1, -1, 5, 3, -8, -3, 5, 1, -1],
   [0, -1, 1, 2, -1, -1]⟩
def wImageDen : Reduced :=
  ⟨[0, 0, 0, 0, 0, 0, -1, 2, 0, -3, 0, 2, 1],
   [],
   [],
   [],
   []⟩

section Formula

variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]

/-- The equation in the second coordinate `w = uv`, homogenized in that coordinate. -/
def wRelation (u n d : R) : R := n^5 + (u^4 - 2*u^3 - u^2 + 2*u + 1)*n^4*d -
  u*(2*u^6 - 2*u^4 + 4*u^3 + 2*u^2 - 2)*n^3*d^2 +
  u^2*(u^8 + u^7 - 2*u^6 + u^5 - u^4 - u^3 - 2*u^2 - u + 1)*n^2*d^3 +
  u^3*(u^8 + u^7 + 2*u^6 + u^5 - 2*u^4 + u^3 - u^2)*n*d^4 + u^10*d^5

/-- Substitute a fraction in the second coordinate, clearing a fourth power of its denominator. -/
def replaceW (encode : List ℤ → R) (p : Reduced) (n d : R) : R :=
  encode p.c0*d^4 + encode p.c1*n*d^3 + encode p.c2*n^2*d^2 +
    encode p.c3*n^3*d + encode p.c4*n^4

def slopeScaled (a b x y : R) : R := 2*x*b-y*a+3*x^2

def psiTwoScaled (a b x y d : R) : R := 2*y*d+a*x+b*d

def psiThreeScaled (a b x d : R) : R :=
  3*x^4*d+(a^2+4*b*d)*x^3+3*a*b*x^2*d+3*b^2*x*d^2+b^3*d^2

end Formula

local notation "C₀" => Bounded.ofReduced
local notation "D₀" => decode

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def wRootTest : Bounded :=
  wRelation (C₀ paramU) (C₀ wImageNum) (C₀ wImageDen)

private theorem wRootTest_zero : D₀ wRootTest.representative = 0 := by
  apply bounded_decode_eq_zero wRootTest (2^4096)
  · decide +kernel
  · simp only [wRootTest, wRelation, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
      bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
      evaluateAt_add, evaluateAt_sub, evaluateAt_neg, evaluateAt_mul, evaluateAt_pow,
      evaluateAt_nat _ 1, evaluateAt_nat _ 2, evaluateAt_nat _ 4]
    decide +kernel

theorem wRootCheck : wRelation u (D₀ wImageNum) (D₀ wImageDen) = 0 := by
  have h := wRootTest_zero
  simp only [wRootTest, wRelation, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
    bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
    decode_add, decode_sub, decode_neg, decode_mul, decode_pow, decode_nat 1, decode_nat 2,
    decode_nat 4, Nat.cast_one, Nat.cast_ofNat, decode_u] at h
  simpa only [wRelation] using h

private def scaleATest : Bounded :=
  (C₀ rden*C₀ sden-C₀ snum*(C₀ rnum-C₀ rden))*C₀ scaleDen - C₀ aScaled*C₀ rden*C₀ sden

private theorem scaleATest_zero : D₀ scaleATest.representative = 0 := by
  apply bounded_decode_eq_zero scaleATest (2^4096)
  · decide +kernel
  · simp only [scaleATest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
      bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
      evaluateAt_add, evaluateAt_sub, evaluateAt_neg, evaluateAt_mul, evaluateAt_pow,
      evaluateAt_nat _ 1, evaluateAt_nat _ 2, evaluateAt_nat _ 4]
    decide +kernel

theorem scaleACheck : (D₀ rden*D₀ sden-D₀ snum*(D₀ rnum-D₀ rden))*D₀ scaleDen = D₀ aScaled*D₀ rden*D₀ sden := by
  have h := scaleATest_zero
  simp only [scaleATest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
    bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
    decode_add, decode_sub, decode_neg, decode_mul, decode_pow, decode_nat 1, decode_nat 2,
    decode_nat 4, Nat.cast_one, Nat.cast_ofNat, decode_u, sub_eq_zero] at h
  exact h

private def scaleBTest : Bounded :=
  -(C₀ rnum*C₀ snum*(C₀ rnum-C₀ rden))*C₀ scaleDen - C₀ bScaled*(C₀ rden)^2*C₀ sden

private theorem scaleBTest_zero : D₀ scaleBTest.representative = 0 := by
  apply bounded_decode_eq_zero scaleBTest (2^4096)
  · decide +kernel
  · simp only [scaleBTest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
      bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
      evaluateAt_add, evaluateAt_sub, evaluateAt_neg, evaluateAt_mul, evaluateAt_pow,
      evaluateAt_nat _ 1, evaluateAt_nat _ 2, evaluateAt_nat _ 4]
    decide +kernel

theorem scaleBCheck : -(D₀ rnum*D₀ snum*(D₀ rnum-D₀ rden))*D₀ scaleDen = D₀ bScaled*(D₀ rden)^2*D₀ sden := by
  have h := scaleBTest_zero
  simp only [scaleBTest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
    bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
    decode_add, decode_sub, decode_neg, decode_mul, decode_pow, decode_nat 1, decode_nat 2,
    decode_nat 4, Nat.cast_one, Nat.cast_ofNat, decode_u, sub_eq_zero] at h
  exact h

private def scaleXTest : Bounded :=
  C₀ snum*(C₀ rnum-C₀ rden)*(C₀ rnum*C₀ sden-C₀ snum*C₀ rden)*C₀ scaleDen - C₀ xScaled*(C₀ rden)^2*(C₀ snum-C₀ sden)^2

private theorem scaleXTest_zero : D₀ scaleXTest.representative = 0 := by
  apply bounded_decode_eq_zero scaleXTest (2^4096)
  · decide +kernel
  · simp only [scaleXTest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
      bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
      evaluateAt_add, evaluateAt_sub, evaluateAt_neg, evaluateAt_mul, evaluateAt_pow,
      evaluateAt_nat _ 1, evaluateAt_nat _ 2, evaluateAt_nat _ 4]
    decide +kernel

theorem scaleXCheck : D₀ snum*(D₀ rnum-D₀ rden)*(D₀ rnum*D₀ sden-D₀ snum*D₀ rden)*D₀ scaleDen = D₀ xScaled*(D₀ rden)^2*(D₀ snum-D₀ sden)^2 := by
  have h := scaleXTest_zero
  simp only [scaleXTest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
    bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
    decode_add, decode_sub, decode_neg, decode_mul, decode_pow, decode_nat 1, decode_nat 2,
    decode_nat 4, Nat.cast_one, Nat.cast_ofNat, decode_u, sub_eq_zero] at h
  exact h

private def scaleYTest : Bounded :=
  (C₀ snum)^2*(C₀ rnum-C₀ rden)^2*(C₀ rnum*C₀ snum-2*C₀ rnum*C₀ sden+C₀ rden*C₀ sden)*C₀ scaleDen - C₀ yScaled*(C₀ rden)^3*(C₀ snum-C₀ sden)^3

private theorem scaleYTest_zero : D₀ scaleYTest.representative = 0 := by
  apply bounded_decode_eq_zero scaleYTest (2^4096)
  · decide +kernel
  · simp only [scaleYTest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
      bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
      evaluateAt_add, evaluateAt_sub, evaluateAt_neg, evaluateAt_mul, evaluateAt_pow,
      evaluateAt_nat _ 1, evaluateAt_nat _ 2, evaluateAt_nat _ 4]
    decide +kernel

theorem scaleYCheck : (D₀ snum)^2*(D₀ rnum-D₀ rden)^2*(D₀ rnum*D₀ snum-2*D₀ rnum*D₀ sden+D₀ rden*D₀ sden)*D₀ scaleDen = D₀ yScaled*(D₀ rden)^3*(D₀ snum-D₀ sden)^3 := by
  have h := scaleYTest_zero
  simp only [scaleYTest, bounded_add_repr, bounded_sub_repr, bounded_neg_repr, bounded_mul_repr,
    bounded_pow_repr, bounded_nat_repr 1, bounded_nat_repr 2, bounded_nat_repr 4, ofReduced_representative,
    decode_add, decode_sub, decode_neg, decode_mul, decode_pow, decode_nat 1, decode_nat 2,
    decode_nat 4, Nat.cast_one, Nat.cast_ofNat, decode_u, sub_eq_zero] at h
  exact h



private def psiTwoBounded : Bounded := psiTwoScaled (C₀ aScaled) (C₀ bScaled) (C₀ xScaled) (C₀ yScaled) (C₀ scaleDen)
private def psiThreeBounded : Bounded := psiThreeScaled (C₀ aScaled) (C₀ bScaled) (C₀ xScaled) (C₀ scaleDen)
private def slopeBounded : Bounded := slopeScaled (C₀ aScaled) (C₀ bScaled) (C₀ xScaled) (C₀ yScaled)

abbrev psiTwoValue : PlaneField := psiTwoScaled (D₀ aScaled) (D₀ bScaled) (D₀ xScaled) (D₀ yScaled) (D₀ scaleDen)
abbrev psiThreeValue : PlaneField := psiThreeScaled (D₀ aScaled) (D₀ bScaled) (D₀ xScaled) (D₀ scaleDen)
abbrev slopeValue : PlaneField := slopeScaled (D₀ aScaled) (D₀ bScaled) (D₀ xScaled) (D₀ yScaled)

abbrev rotated (p : Reduced) : Reduced := replaceW ofCoefficient p wImageNum wImageDen

private def rotateATest : Bounded :=
  replaceW (C₀ ∘ ofCoefficient) aScaled (C₀ wImageNum) (C₀ wImageDen) * psiTwoBounded^4 -
  psiThreeBounded*(C₀ aScaled*psiTwoBounded+2*slopeBounded*C₀ scaleDen)*(C₀ wImageDen)^4*C₀ scaleDen

private def rotateBTest : Bounded :=
  replaceW (C₀ ∘ ofCoefficient) bScaled (C₀ wImageNum) (C₀ wImageDen) * psiTwoBounded^8 -
  psiThreeBounded^3*(C₀ scaleDen)*(C₀ wImageDen)^4*C₀ scaleDen

private theorem rotateATest_zero : D₀ rotateATest.representative = 0 := by
  apply bounded_decode_eq_zero rotateATest (2^4096)
  · decide +kernel
  · simp only [rotateATest, psiTwoBounded, psiThreeBounded, slopeBounded, replaceW, psiTwoScaled,
      psiThreeScaled, slopeScaled, Function.comp_apply, bounded_add_repr, bounded_sub_repr, bounded_mul_repr,
      bounded_pow_repr, bounded_nat_repr 2, bounded_nat_repr 3, bounded_nat_repr 4, ofReduced_representative,
      evaluateAt_add, evaluateAt_sub, evaluateAt_mul, evaluateAt_pow, evaluateAt_nat _ 2,
      evaluateAt_nat _ 3, evaluateAt_nat _ 4]
    decide +kernel

private theorem rotateBTest_zero : D₀ rotateBTest.representative = 0 := by
  apply bounded_decode_eq_zero rotateBTest (2^4096)
  · decide +kernel
  · simp only [rotateBTest, psiTwoBounded, psiThreeBounded, replaceW, psiTwoScaled, psiThreeScaled,
      Function.comp_apply, bounded_add_repr, bounded_sub_repr, bounded_mul_repr, bounded_pow_repr,
      bounded_nat_repr 2, bounded_nat_repr 3, bounded_nat_repr 4, ofReduced_representative,
      evaluateAt_add, evaluateAt_sub, evaluateAt_mul, evaluateAt_pow, evaluateAt_nat _ 2,
      evaluateAt_nat _ 3, evaluateAt_nat _ 4]
    decide +kernel

/-- The numerators of the two rules for the sixth-multiple `a` parameter agree. -/
theorem rotateACheck : decode (rotated aScaled)*psiTwoValue^4 =
    psiThreeValue*(decode aScaled*psiTwoValue+2*slopeValue*decode scaleDen)*(decode wImageDen)^4*decode scaleDen := by
  have h := rotateATest_zero
  simp only [rotateATest, rotated, psiTwoBounded, psiThreeBounded, slopeBounded, replaceW, psiTwoValue,
    psiThreeValue, slopeValue, psiTwoScaled, psiThreeScaled, slopeScaled, Function.comp_apply,
    bounded_add_repr, bounded_sub_repr, bounded_mul_repr, bounded_pow_repr, bounded_nat_repr 2,
    bounded_nat_repr 3, bounded_nat_repr 4, ofReduced_representative, decode_add, decode_sub,
    decode_mul, decode_pow, decode_nat 2, decode_nat 3, decode_nat 4, Nat.cast_ofNat, sub_eq_zero] at h ⊢
  exact h

/-- The numerators of the two rules for the sixth-multiple `b` parameter agree. -/
theorem rotateBCheck : decode (rotated bScaled)*psiTwoValue^8 =
    psiThreeValue^3*(decode scaleDen)*(decode wImageDen)^4*decode scaleDen := by
  have h := rotateBTest_zero
  simp only [rotateBTest, rotated, psiTwoBounded, psiThreeBounded, replaceW, psiTwoValue,
    psiThreeValue, psiTwoScaled, psiThreeScaled, Function.comp_apply, bounded_add_repr, bounded_sub_repr,
    bounded_mul_repr, bounded_pow_repr, bounded_nat_repr 2, bounded_nat_repr 3, bounded_nat_repr 4,
    ofReduced_representative, decode_add, decode_sub, decode_mul, decode_pow, decode_nat 2,
    decode_nat 3, decode_nat 4, Nat.cast_ofNat, sub_eq_zero] at h ⊢
  exact h

theorem psiTwoValue_ne_zero : psiTwoValue ≠ 0 := by
  have h : decode (psiTwoScaled aScaled bScaled xScaled yScaled scaleDen) ≠ 0 := by
    apply decode_ne_zero_of_specializeOne
    simp only [psiTwoScaled, specializeOne_add, specializeOne_mul, specializeOne_ofNat 2]
    decide +kernel
  simpa only [psiTwoValue, psiTwoScaled, decode_add, decode_mul, decode_nat 2, Nat.cast_ofNat] using h

#print axioms wRootCheck
#print axioms rotateACheck
#print axioms rotateBCheck

end
end Remark35Rational.PlaneCoordinates
