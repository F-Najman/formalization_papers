import Paper63RetainedRefinementCommon
import Paper63Standalone34Auxiliary
import Theorem13bRationalCompact

/-! A rational coarse modular model at a fixed fine presentation of the retained level. -/

open AlgebraicGeometry CategoryTheory
open IgusaAuxiliaryModuli Theorem13 Paper63RetainedRefinement
open scoped MatrixGroups

namespace Paper63RetainedCanonical

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The fine level used to define the rational model independently of a reduction prime. -/
abbrev fixedLevel (N : ℕ) : ℕ := 4 * N

theorem dvd_fixedLevel (N : ℕ) : N ∣ fixedLevel N :=
  dvd_mul_left N 4

instance fixedLevel_neZero (N : ℕ) [NeZero N] : NeZero (fixedLevel N) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne N)⟩

theorem fixedLevel_fine (N : ℕ) [NeZero N] : 4 ≤ fixedLevel N :=
  Nat.le_mul_of_pos_right _ (NeZero.pos N)

variable (N : ℕ) [NeZero N] (G : Subgroup (GL (Fin 2) (ZMod N)))

/-- The subgroup at the fixed fine level is the preimage of the retained subgroup. -/
abbrev fixedSubgroup : Subgroup (GL (Fin 2) (ZMod (fixedLevel N))) :=
  G.comap (reduceGL (dvd_fixedLevel N))

/-- The proper rational modular curve attached to the retained subgroup. -/
abbrev rationalCurve : Scheme :=
  rationalXG (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)

/-- The noncuspidal rational coarse modular open at the retained level. -/
abbrev rationalOpen : Scheme :=
  rationalCoarseOpen (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)

/-- The structure morphism of the fixed rational model. -/
abbrev rationalCurveStructure : rationalCurve N G ⟶ Spec (.of ℚ) :=
  rationalXGStructure (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)

/-- The structure morphism of the noncuspidal rational open. -/
abbrev rationalOpenStructure : rationalOpen N G ⟶ Spec (.of ℚ) :=
  rationalCoarseStructure (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)

/-- The dense open inclusion into the fixed rational compactification. -/
abbrev rationalOpenInclusion : rationalOpen N G ⟶ rationalCurve N G :=
  rationalXGOpen (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)

@[reassoc]
theorem rationalOpenInclusion_over :
    rationalOpenInclusion N G ≫ rationalCurveStructure N G = rationalOpenStructure N G :=
  rationalXGOpen_over (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)

/-- The diamond of a retained unit on the noncuspidal rational coarse open. -/
abbrev rationalOpenDiamond (u : (ZMod N)ˣ) : rationalOpen N G ≅ rationalOpen N G :=
  rationalCoarseRetainedDiamond (dvd_fixedLevel N) G (fixedLevel_fine N) u

@[reassoc]
theorem rationalOpenDiamond_over (u : (ZMod N)ˣ) :
    (rationalOpenDiamond N G u).hom ≫ rationalOpenStructure N G = rationalOpenStructure N G :=
  rationalCoarseRetainedDiamond_over (dvd_fixedLevel N) G (fixedLevel_fine N) u

private abbrev commonLevel (M : ℕ) : ℕ := (fixedLevel N).lcm M
private theorem commonLevel_pos (M : ℕ) [NeZero M] : 0 < commonLevel N M :=
  Nat.lcm_pos (NeZero.pos (fixedLevel N)) (NeZero.pos M)
private instance commonLevel_neZero (M : ℕ) [NeZero M] : NeZero (commonLevel N M) :=
  ⟨(commonLevel_pos N M).ne'⟩

omit [NeZero N] in
private theorem fixed_dvd_common (M : ℕ) : fixedLevel N ∣ commonLevel N M :=
  Nat.dvd_lcm_left _ _
omit [NeZero N] in
private theorem fine_dvd_common (M : ℕ) : M ∣ commonLevel N M :=
  Nat.dvd_lcm_right _ _
private theorem commonLevel_fine (M : ℕ) [NeZero M] : 4 ≤ commonLevel N M :=
  (fixedLevel_fine N).trans (Nat.le_of_dvd (commonLevel_pos N M) (fixed_dvd_common N M))

variable {M : ℕ} [NeZero M] (hNM : N ∣ M) (hM : 4 ≤ M)
local notation "H" => G.comap (reduceGL hNM)

/-- Identification with any fine presentation through the least common multiple of the
two levels. The comparison takes place over ℚ for every fine level. -/
def rationalOpenComparison : rationalOpen N G ≅ rationalCoarseOpen M H hM :=
  rationalCoarseCommonRefinementIso (dvd_fixedLevel N) hNM (fixed_dvd_common N M)
    (fine_dvd_common N M) G (fixedLevel_fine N) hM (commonLevel_fine N M)

@[reassoc]
theorem rationalOpenComparison_over :
    (rationalOpenComparison N G hNM hM).hom ≫ rationalCoarseStructure M H hM =
      rationalOpenStructure N G :=
  rationalCoarseCommonRefinementIso_over (dvd_fixedLevel N) hNM (fixed_dvd_common N M)
    (fine_dvd_common N M) G (fixedLevel_fine N) hM (commonLevel_fine N M)

@[reassoc]
theorem rationalOpenComparison_diamond (u : (ZMod N)ˣ) (a : (ZMod M)ˣ)
    (ha : ZMod.unitsMap hNM a = u) :
    (rationalOpenDiamond N G u).hom ≫ (rationalOpenComparison N G hNM hM).hom =
      (rationalOpenComparison N G hNM hM).hom ≫ (rationalCoarseScalarDiamond H hM a).hom := by
  rw [← rationalCoarseRetainedDiamond_eq_of_unitsMap_eq hNM G hM u a ha]
  exact rationalCoarseCommonRefinementIso_retainedDiamond (dvd_fixedLevel N) hNM
    (fixed_dvd_common N M) (fine_dvd_common N M) G (fixedLevel_fine N) hM (commonLevel_fine N M) u

omit [NeZero N] [NeZero M] in
/-- Reducing the unit given by a coprime natural number gives the unit of the same
integer at the retained level. -/
theorem unitsMap_unitOfCoprime {p : ℕ} (hpM : p.Coprime M) (hpN : p.Coprime N) :
    ZMod.unitsMap hNM (ZMod.unitOfCoprime p hpM) = ZMod.unitOfCoprime p hpN := by
  apply Units.ext
  change ZMod.castHom hNM (ZMod N) (p : ZMod M) = (p : ZMod N)
  exact map_natCast _ _

#print axioms rationalOpenComparison_over
#print axioms rationalOpenComparison_diamond
#print axioms unitsMap_unitOfCoprime

end
end Paper63RetainedCanonical
