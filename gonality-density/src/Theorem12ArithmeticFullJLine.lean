import Theorem12ArithmeticFullFamily

/-! The full-level arithmetic open is finite over the affine (j)-line. -/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry
open NajmanSupersingular.YOneModel SectionFive.GoodPrime

namespace TheoremTwelve.ArithmeticFull
noncomputable section

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hp : ¬ p ∣ N)

local notation "B" => PrimeToLevelRing N
local notation "R" => DVR p
local notation "S" => Spec (CommRingCat.of R)

private theorem affineJ_over :
    primeToLevelModularAffineJMap N ≫ Spec.algebraMap B B[X] =
      levelStructure N (levelInvertBase N) := by
  calc
    _ = (primeToLevelModularAffineJMap N ≫ projectiveLine.polynomialChartι B 0) ≫
        (projectiveLine B ↘ levelInvertBase N) := by
          rw [Category.assoc, projectiveLine.polynomialChartι_over]
    _ = _ := by rw [primeToLevelModularAffineJMap_comp, primeToLevelModularJMap_comp]

private abbrev yOneProjection := levelProjection N (baseMap p N hp)

private abbrev affineProjection :
    Spec (.of R[X]) ⟶ Spec (.of B[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap p N hp)))

omit [NeZero N] in
private theorem isPullback_affineProjection :
    IsPullback (affineProjection N p hp) (Spec.algebraMap R R[X])
      (Spec.algebraMap B B[X]) (baseMap p N hp) := by
  let : Algebra B R := (coefficientMap p N hp).toAlgebra
  exact isPullback_SpecMap_polynomial B R

private theorem isPullback_yOneProjection :
    IsPullback (yOneProjection N p hp) (levelStructure N S)
      (primeToLevelModularAffineJMap N ≫ Spec.algebraMap B B[X]) (baseMap p N hp) := by
  rw [affineJ_over]
  exact isPullback_levelProjection N (baseMap p N hp)

/-- The affine (j)-map of the fine single-point model over the good-prime DVR. -/
def goodPrimeYOneAffineJ : (EllObj.yOne S N).base ⟶ Spec (.of R[X]) :=
  (isPullback_affineProjection N p hp).lift
    (yOneProjection N p hp ≫ primeToLevelModularAffineJMap N) (levelStructure N S)
    (by rw [Category.assoc]; exact (isPullback_yOneProjection N p hp).w)

theorem isPullback_goodPrimeYOneAffineJ :
    IsPullback (yOneProjection N p hp) (goodPrimeYOneAffineJ N p hp)
      (primeToLevelModularAffineJMap N) (affineProjection N p hp) :=
  (isPullback_yOneProjection N p hp).of_bot' (isPullback_affineProjection N p hp)

@[reassoc]
theorem goodPrimeYOneAffineJ_over :
    goodPrimeYOneAffineJ N p hp ≫ Spec.algebraMap R R[X] = levelStructure N S :=
  (isPullback_affineProjection N p hp).lift_snd _ _ _

/-- The arithmetic (j)-map is finite on the full-level open. -/
def goodPrimeAffineJ (h4 : 4 ≤ N) : (goodPrimeFamily N p hp h4).base ⟶ Spec (.of R[X]) :=
  forgetFirst N (goodPrimeLevel N p hp) h4 ≫ goodPrimeYOneAffineJ N p hp

instance goodPrimeAffineJ_finite (h4 : 4 ≤ N) : IsFinite (goodPrimeAffineJ N p hp h4) := by
  let _ := (finiteEtale_forgetFirst N (goodPrimeLevel N p hp) h4).1
  let _ : IsFinite (goodPrimeYOneAffineJ N p hp) :=
    MorphismProperty.of_isPullback (isPullback_goodPrimeYOneAffineJ N p hp)
    (affineJMap_isFinite N h4)
  unfold goodPrimeAffineJ
  infer_instance

@[reassoc]
theorem goodPrimeAffineJ_over (h4 : 4 ≤ N) :
    goodPrimeAffineJ N p hp h4 ≫ Spec.algebraMap R R[X] =
      (goodPrimeFamily N p hp h4).structureMap := by
  rw [goodPrimeAffineJ, Category.assoc, goodPrimeYOneAffineJ_over]
  exact forgetFirst_over N (goodPrimeLevel N p hp) h4

#print axioms goodPrimeAffineJ_finite
#print axioms goodPrimeAffineJ_over

end
end TheoremTwelve.ArithmeticFull
