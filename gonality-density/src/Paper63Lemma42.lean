import Lemma42Arithmetic
import Lemma42Henselian
import Lemma42GeometricFibres
import SectionFiveGoodPrimeModel

/-! # Paper 63, Lemma 4.2, over ℚ and the residue field of ℤ localized at p -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

attribute [local instance] genericDegree genericFull

section DVR

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (IsLocalRing.ResidueField R)] [Field K] [PerfectField K] [Algebra R K] [IsFractionRing R K]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

local notation "qη" => pullback.fst (Spec.algebraMap R K) p
local notation "q₀" => pullback.fst (Spec.algebraMap R (IsLocalRing.ResidueField R)) p

attribute [local instance] domain_hensel dvr_hensel perfect_residue_hensel

set_option backward.isDefEq.respectTransparency false in
/-- The good reduction principle required by the arithmetic transport follows
from the actual model of the prescribed subgroup over the ordinary Henselization. -/
theorem henselizedInclusionModelPrinciple : HenselizedInclusionModelPrinciple p := by
  intro A j hj
  exact ⟨modelOfInclusion (pullback.fst (Spec.algebraMap R (henselTraitRing R)) p) A j⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 4.2 over an arbitrary DVR with perfect generic and residue fields. -/
theorem lemma42_dvr (A : AbelianVariety K) (j : Grp.mk A.toOver ⟶ Grp.mk (picardComponent qη 0))
    [IsClosedImmersion j.hom.hom.left] (d : ℕ)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent qη (d : ℤ))
    (hd : d < geometricGonality q₀)
    (hgen : Set.range ((j.hom.hom ≫ picardComponentι qη 0) ≫
      (leftTranslation (a ≫ picardComponentι qη (d : ℤ))).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism qη (arithmeticDivisorRepresentative p d)).left) :
    ArithmeticReduction p A j d (a ≫ picardComponentι qη (d : ℤ)) :=
  exists_lemma42_arithmetic_marked_reduction p (henselizedInclusionModelPrinciple p) A j d
    (a ≫ picardComponentι qη (d : ℤ)) hd hgen

end DVR

section Rational

variable (p : ℕ) [Fact p.Prime]

local notation "R" => SectionFive.GoodPrime.DVR p
local notation "κ" => IsLocalRing.ResidueField (SectionFive.GoodPrime.DVR p)

local instance rationalFraction : IsFractionRing R ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (SectionFive.GoodPrime.prime p).asIdeal.primeCompl R ℚ

local instance perfectPrimeResidue : PerfectField κ :=
  PerfectField.of_ringEquiv (SectionFive.GoodPrime.residueFieldIso p).symm

variable {C : Scheme} (f : C ⟶ Spec (.of (SectionFive.GoodPrime.DVR p)))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

local notation "Cη" => pullback.fst (Spec.algebraMap R ℚ) f
local notation "C₀" => pullback.fst (Spec.algebraMap R κ) f

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 4.2. The generic curve and translating point are over ℚ. The divisor
and the kernel live over the original residue field of ℤ_(p), canonically 𝔽_p
via `SectionFive.GoodPrime.residueFieldIso p`. -/
theorem paper63_lemma42 (A : AbelianVariety ℚ)
    (j : Grp.mk A.toOver ⟶ Grp.mk (picardComponent Cη 0)) [IsClosedImmersion j.hom.hom.left]
    (d : ℕ) (a : 𝟙_ (Over (Spec (.of ℚ))) ⟶ picardComponent Cη (d : ℤ))
    (hd : d < geometricGonality C₀)
    (hgen : Set.range ((j.hom.hom ≫ picardComponentι Cη 0) ≫
      (leftTranslation (a ≫ picardComponentι Cη (d : ℤ))).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism Cη (arithmeticDivisorRepresentative f d)).left) :
    ArithmeticReduction f A j d (a ≫ picardComponentι Cη (d : ℤ)) :=
  lemma42_dvr f A j d a hd hgen

end Rational
end
end Lemma42

#print axioms Lemma42.paper63_lemma42
