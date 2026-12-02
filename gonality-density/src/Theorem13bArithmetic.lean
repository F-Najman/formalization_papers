import Theorem12ArithmeticFullJLine
import ModularJLineFinite
import Theorem13b

/-! # The finite arithmetic compactification of the fine cover used for X_G -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry SectionFive.GoodPrime
open TheoremTwelve.ArithmeticFull
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "Y" => EllObj.base (goodPrimeFamily N p hg hl)
local notation "j" => goodPrimeAffineJ N p hg hl

/-- The arithmetic full-level j-map with projective target. -/
abbrev fullProjectiveJ : Y ⟶ projectiveLine R := j ≫ projectiveLine.polynomialChartι R 0

/-- Normalization of the projective j-line in the full marking scheme over ℤ_(p). -/
abbrev compactFull := (fullProjectiveJ N p hg hl).normalization

theorem fullProjectiveJ_affine : IsAffineHom (fullProjectiveJ N p hg hl) := by
  have : IsAffineHom (fullProjectiveJ N p hg hl ≫ (projectiveLine R ↘ Spec (.of R))) := by
    rw [fullProjectiveJ, Category.assoc, projectiveLine.polynomialChartι_over, goodPrimeAffineJ_over]
    infer_instance
  exact IsAffineHom.of_comp _ (projectiveLine R ↘ Spec (.of R))

theorem compactFull_finite : IsFinite (fullProjectiveJ N p hg hl).fromNormalization := by
  have : Ring.IsJapanese R := Ring.isJapanese_of_isLocalization (prime p).asIdeal.primeCompl R
  have : Ring.IsNagata (Polynomial R) := Ring.IsNagata.polynomial_of_isPrincipalIdealRing
  let f := (goodPrimeFamily N p hg hl).structureMap
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsRegular Y := IsRegular.of_smooth f
  have : AlgebraicGeometry.IsReduced Y := isReduced_of_isReduced_stalk Y
  have : LocallyOfFiniteType (fullProjectiveJ N p hg hl) := inferInstanceAs (LocallyOfFiniteType (j ≫ projectiveLine.polynomialChartι R 0))
  have := fullProjectiveJ_affine N p hg hl
  exact projectiveLine.isFinite_fromNormalization _

abbrev compactFullStructure : compactFull N p hg hl ⟶ Spec (.of R) :=
  (fullProjectiveJ N p hg hl).fromNormalization ≫ (projectiveLine R ↘ Spec (.of R))

set_option backward.isDefEq.respectTransparency true in
private theorem proper_of_finite {A : Type} [CommRing A] {X : Scheme} (q : X ⟶ projectiveLine A)
    [IsFinite q] : IsProper (q ≫ (projectiveLine A ↘ Spec (.of A))) := by infer_instance

theorem compactFull_proper : IsProper (compactFullStructure N p hg hl) := by
  have := compactFull_finite N p hg hl
  exact proper_of_finite _

theorem compactFull_openImmersion : IsOpenImmersion (fullProjectiveJ N p hg hl).toNormalization := by
  have := fullProjectiveJ_affine N p hg hl
  have : LocallyQuasiFinite (fullProjectiveJ N p hg hl) :=
    inferInstanceAs (LocallyQuasiFinite (j ≫ projectiveLine.polynomialChartι R 0))
  have : LocallyOfFiniteType (fullProjectiveJ N p hg hl) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ projectiveLine.polynomialChartι R 0))
  infer_instance

theorem compactFull_open_over : (fullProjectiveJ N p hg hl).toNormalization ≫
    compactFullStructure N p hg hl = (goodPrimeFamily N p hg hl).structureMap := by
  rw [compactFullStructure, ← Category.assoc, Scheme.Hom.toNormalization_fromNormalization,
    fullProjectiveJ, Category.assoc, projectiveLine.polynomialChartι_over, goodPrimeAffineJ_over]

#print axioms compactFull_finite
#print axioms compactFull_proper
#print axioms compactFull_openImmersion
end
end Theorem13
