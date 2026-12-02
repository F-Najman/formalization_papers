import Theorem13RepresentableAut
import Theorem13bArithmetic
import IgusaAuxiliaryModuliQuotient

/-! # The arithmetic open modular quotient over the good-prime DVR -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open scoped MatrixGroups

namespace Theorem13
noncomputable section

variable {B : Scheme} (N : ℕ) [NeZero N] (hn : ∀ b : B, (N : B.residueField b) ≠ 0)
variable (hl : 3 ≤ N) (G : Subgroup (GL (Fin 2) (ZMod N)))

/-- Transport the change of marking through the representing family. -/
def arithmeticFamilyAction : Gᵐᵒᵖ →* Aut (family N hn hl) :=
  (represents N hn hl).autMulHom.comp ((ModuliProblem.gammaAction B N).comp G.subtype.op)

abbrev arithmeticAction : Gᵐᵒᵖ →* Aut (family N hn hl).base :=
  ((EllObj.forget B ⋙ Over.forget B).mapAut _).comp (arithmeticFamilyAction N hn hl G)

@[reassoc] theorem arithmeticAction_over (g : Gᵐᵒᵖ) :
    ((arithmeticAction N hn hl G) g).asIso.hom ≫ (family N hn hl).structureMap =
      (family N hn hl).structureMap :=
  ((arithmeticFamilyAction N hn hl G g).asIso.hom).base_structureMap

theorem arithmeticAction_j (g : Gᵐᵒᵖ) :
    ((arithmeticAction N hn hl G) g).asIso.hom.appTop (family N hn hl).curve.j =
      (family N hn hl).curve.j := by
  let m := (arithmeticFamilyAction N hn hl G g).asIso.hom
  exact EllipticCurveGeom.appTop_j_of_isPullback m.isPullback m.zero_total

variable (p : ℕ) [Fact p.Prime] (hg : ¬ p ∣ N) (h4 : 4 ≤ N)
local notation "R" => DVR p
private abbrev goodAction (h4 : 4 ≤ N) := arithmeticAction N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans h4) G
local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

/-- The arithmetic coarse open over ℤ_(p), built as the affine invariant quotient. -/
abbrev arithmeticCoarseOpen := IgusaAuxiliaryModuli.affineSchemeQuotient (goodAction N G p hg h4)

abbrev arithmeticCoarseProjection :
    (goodPrimeFamily N p hg h4).base ⟶ arithmeticCoarseOpen N G p hg h4 :=
  IgusaAuxiliaryModuli.affineSchemeQuotientπ (goodAction N G p hg h4)

theorem arithmeticCoarseProjection_finite : IsFinite (arithmeticCoarseProjection N G p hg h4) := by
  have : IsAffine (family N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans h4)).base := goodPrimeFamily_affine N p hg h4
  exact IgusaAuxiliaryModuli.affineSchemeQuotientπ_finite (goodAction N G p hg h4)
    (goodPrimeFamily N p hg h4).structureMap (arithmeticAction_over N _ _ G)

#print axioms arithmeticFamilyAction
#print axioms arithmeticAction_j
#print axioms arithmeticCoarseProjection_finite
end
end Theorem13
