import Remark35RationalCertificate

/-! Computation of the normalized 25-torsion condition on the plane model. -/

namespace Remark35Rational
open Certificate

section Homogeneous

variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 5] [OfNat R 6] [OfNat R 7]
  [OfNat R 9] [OfNat R 10] [OfNat R 15] [OfNat R 16] [OfNat R 18] [OfNat R 19]
  [OfNat R 35] [OfNat R 50] [OfNat R 51] [OfNat R 60] [OfNat R 70] [OfNat R 85]

def hom₂ (rn rd sn sd : R) : R := rn*sn^2 - 3*rn*sn*sd + rn*sd^2 + rd*sn^2

def hom3 (rn rd sn sd : R) : R :=
  (rn^3) * (sd^5) +
  (rn^2*rd) * (-sn^5 + 7*sn^4*sd - 18*sn^3*sd^2 + 19*sn^2*sd^3 - 10*sn*sd^4) +
  (rn*rd^2) * (-sn^5 + 4*sn^4*sd - 5*sn^2*sd^3 + 5*sn*sd^4) +
  (rd^3) * (-sn^5 + sn^4*sd - sn^3*sd^2 + sn^2*sd^3 - sn*sd^4)
def hom4 (rn rd sn sd : R) : R :=
  (rn^5) * (sn^2*sd^5 - 5*sn*sd^6 + 5*sd^7) +
  (rn^4*rd) * (5*sn^2*sd^5 - 10*sd^7) +
  (rn^3*rd^2) * (-sn^7 + 9*sn^6*sd - 35*sn^5*sd^2 + 70*sn^4*sd^3 - 85*sn^3*sd^4 + 51*sn^2*sd^5 - 9*sn*sd^6 + 10*sd^7) +
  (rn^2*rd^3) * (10*sn^5*sd^2 - 35*sn^4*sd^3 + 60*sn^3*sd^4 - 50*sn^2*sd^5 + 10*sn*sd^6 - 5*sd^7) +
  (rn*rd^4) * (-sn^7 + 3*sn^6*sd - 6*sn^5*sd^2 + 10*sn^4*sd^3 - 15*sn^3*sd^4 + 16*sn^2*sd^5 - 3*sn*sd^6 + sd^7) +
  (rd^5) * (-sn^2*sd^5)

end Homogeneous

namespace PlaneCoordinates

def xnum : Reduced := -(paramW + paramU) *
  (paramU^5 + paramU^3*paramW + paramU^4 - paramW^2 - paramW)

def xden : Reduced := paramU^2 * (paramU^5 + paramU^3*paramW + paramU^4 -
  paramU^2*paramW - paramU^3 - paramW^2 - paramU*paramW)

def ynum : Reduced := paramU^2-paramW-paramU

def yden : Reduced := paramU^2

def rnum : Reduced := xnum^2*ynum - xnum*xden*ynum + xden^2*(ynum-yden)

def rden : Reduced := xnum^2*ynum - xnum*xden*yden

def snum : Reduced := xnum*ynum + xden*(yden-ynum)

def sden : Reduced := xnum*ynum

def h₂ : Reduced := hom₂ rnum rden snum sden

def h₃ : Reduced := hom3 rnum rden snum sden

def h₄ : Reduced := hom4 rnum rden snum sden

def torsionNumerator : Reduced := rnum*h₃^3 - rden*h₄*h₂^4

end PlaneCoordinates
end Remark35Rational
