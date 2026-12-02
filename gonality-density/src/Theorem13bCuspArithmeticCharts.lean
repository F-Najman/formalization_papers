import Theorem13bCuspAbsoluteEtale
import Theorem13bCuspQuotientCharts
import Theorem13bArithmeticModel

/-! Tame normalization of the arithmetic full-level j-cover on the Tate disk. -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open NajmanSupersingular.YOneModel
open scoped PowerSeries MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)
variable (C : Type) [CommRing C] [Algebra (DVR p) C] [Algebra (PrimeToLevelRing N) C]

local notation "R" => DVR p
local notation "B" => PrimeToLevelRing N
local notation "D" => PuncturedTateDisk C
local notation "J" => arithmeticTateAffineJ p C

/-- The arithmetic full-level scheme on the punctured Tate disk. -/
abbrev arithmeticFullTatePuncture := pullback (goodPrimeAffineJ N p hg hl) J

/-- The structure map of the arithmetic full-level puncture. -/
abbrev arithmeticFullTatePunctureToDisk :
    arithmeticFullTatePuncture N p hg hl C ⟶ Spec (.of D) := pullback.snd _ _

local notation "u" => arithmeticFullTatePunctureToDisk N p hg hl C

/-- The integral closure of the formal Tate disk in the actual arithmetic full-level
punctured j-algebra has standard tame charts. -/
theorem arithmeticFullTateIntegralClosure_has_tameCharts [IsDomain C] [IsLocalRing C] [IsRegularRing C]
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg))
    (ζ : Cˣ) (hζ : (cyclotomic N C).IsRoot (ζ : C)) :
    let := tateSectionsPowerSeriesAlgebra C u
    IsFiniteProductOfStandardTameCovers C⟦X⟧
      (integralClosure C⟦X⟧ Γ(arithmeticFullTatePuncture N p hg hl C, ⊤)) PowerSeries.X := by
  let m := arithmeticFullTateComparison N p hg hl C
  have : Surjective m := arithmeticFullTateComparison_surjective N p hg hl C
  have ⟨_, _⟩ := arithmeticFullTatePullback_finite_etale N p hg hl C ht
  exact tateSections_integralClosure_has_tameCharts N C u m
    (arithmeticFullTateComparison_over N p hg hl C) ζ hζ

variable (G : Subgroup (GL (Fin 2) (ZMod N)))
local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

/-- The arithmetic coarse open on the punctured Tate disk. -/
abbrev arithmeticCoarseTatePuncture := pullback (coarseAffineJ N p G hg hl) J

/-- The structure map of the arithmetic coarse puncture. -/
abbrev arithmeticCoarseTatePunctureToDisk :
    arithmeticCoarseTatePuncture N p hg hl C G ⟶ Spec (.of D) := pullback.snd _ _

local notation "v" => arithmeticCoarseTatePunctureToDisk N p hg hl C G

private def arithmeticCoarseAffineJProjection :
    Over.mk (goodPrimeAffineJ N p hg hl) ⟶ Over.mk (coarseAffineJ N p G hg hl) :=
  Over.homMk (arithmeticCoarseProjection N G p hg hl) (coarseAffineJ_comp N p G hg hl)

/-- The map on punctured Tate pullbacks induced by the arithmetic subgroup quotient. -/
def arithmeticTatePunctureProjection :
    arithmeticFullTatePuncture N p hg hl C ⟶ arithmeticCoarseTatePuncture N p hg hl C G :=
  ((Over.pullback J).map (arithmeticCoarseAffineJProjection N p hg hl G)).left

theorem arithmeticTatePunctureProjection_surjective :
    Surjective (arithmeticTatePunctureProjection N p hg hl C G) := by
  have : IsAffine (goodPrimeFamily N p hg hl).base := goodPrimeFamily_affine N p hg hl
  have : Surjective (arithmeticCoarseProjection N G p hg hl) :=
    inferInstanceAs (Surjective (IgusaAuxiliaryModuli.affineSchemeQuotientπ _))
  exact MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left J (arithmeticCoarseAffineJProjection N p hg hl G)).flip
    (inferInstance : Surjective (arithmeticCoarseProjection N G p hg hl))

/-- The same tame chart calculation applies to an arithmetic subgroup quotient once the
coarse j-map is étale over the punctured Tate disk. -/
theorem arithmeticCoarseTateIntegralClosure_has_tameCharts_of_etale
    [IsDomain C] [IsLocalRing C] [IsRegularRing C] [Etale v]
    (ζ : Cˣ) (hζ : (cyclotomic N C).IsRoot (ζ : C)) :
    let := tateSectionsPowerSeriesAlgebra C v
    IsFiniteProductOfStandardTameCovers C⟦X⟧
      (integralClosure C⟦X⟧ Γ(arithmeticCoarseTatePuncture N p hg hl C G, ⊤)) PowerSeries.X := by
  let m := arithmeticFullTateComparison N p hg hl C
  let q := arithmeticTatePunctureProjection N p hg hl C G
  have : Surjective m := arithmeticFullTateComparison_surjective N p hg hl C
  have : Surjective q := arithmeticTatePunctureProjection_surjective N p hg hl C G
  have : IsFinite (coarseAffineJ N p G hg hl) := coarseAffineJ_finite N p G hg hl
  have : IsFinite v := inferInstanceAs (IsFinite (pullback.snd (coarseAffineJ N p G hg hl) J))
  have hq : q ≫ v = u := Over.w ((Over.pullback J).map (arithmeticCoarseAffineJProjection N p hg hl G))
  exact tateSections_integralClosure_has_tameCharts N C v (m ≫ q)
    (by rw [Category.assoc, hq]; exact arithmeticFullTateComparison_over N p hg hl C) ζ hζ

#print axioms arithmeticFullTateIntegralClosure_has_tameCharts
#print axioms arithmeticTatePunctureProjection_surjective
#print axioms arithmeticCoarseTateIntegralClosure_has_tameCharts_of_etale

end
end Theorem13
