import Paper63RetainedCanonicalBase
import Paper63Standalone34RationalScalar
import Theorem13bRationalCompactIntegral
import DensityTernaryModular

/-! A fixed projective rational model and its comparison with every good-prime presentation. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime IgusaAuxiliaryModuli Theorem13 Paper63RetainedRefinement
open scoped MatrixGroups

namespace Paper63RetainedCanonical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N : ℕ) [NeZero N] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)

local notation "S" => Spec (CommRingCat.of ℚ)
local notation "X" => rationalCurve N G
local notation "U" => rationalOpen N G
local notation "r" => rationalCurveStructure N G
local notation "s" => rationalOpenStructure N G
local notation "j" => rationalOpenInclusion N G

include hd in
private theorem fixedSubgroup_fullDeterminant :
    (fixedSubgroup N G).map Matrix.GeneralLinearGroup.det = ⊤ :=
  Paper63Standalone34.liftSubgroup_fullDeterminant (dvd_fixedLevel N) G hd

include hd in
theorem rationalCurve_integral : IsIntegral X :=
  rationalXG_integral (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)
    (fixedSubgroup_fullDeterminant N G hd)

include hd in
theorem rationalCurve_projective : (rationalCurve N G).IsProjectiveOver ℚ :=
  rationalXG_projective (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)
    (fixedSubgroup_fullDeterminant N G hd)

theorem rationalCurve_smooth : Smooth r :=
  rationalXG_smooth (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)

include hd in
private theorem exists_rationalCurveDiamond (u : (ZMod N)ˣ) :
    ∃ d : X ≅ X, d.hom ≫ r = r ∧ j ≫ d.hom = (rationalOpenDiamond N G u).hom ≫ j := by
  let _ : Scheme.Over X S := ⟨r⟩
  let _ : Scheme.Over U S := ⟨s⟩
  have : IsIntegral X := rationalCurve_integral N G hd
  have : Nonempty U := rationalCoarseOpen_nonempty (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)
  have : IsIntegral U := AlgebraicGeometry.isIntegral_of_isOpenImmersion j
  have : IsProper (X ↘ S) := rationalXG_isProper (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)
  have : (rationalCurve N G).IsCurveOver ℚ := Scheme.isCurveOver_iff.mpr
    ⟨‹IsIntegral X›, ‹IsProper (X ↘ S)›, rationalXG_dimension (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N)⟩
  have : Smooth (X ↘ S) := rationalCurve_smooth N G
  have : Scheme.Hom.IsOver j S := ⟨rationalOpenInclusion_over N G⟩
  let d := rationalOpenDiamond N G u
  have : d.hom.IsOver S := ⟨rationalOpenDiamond_over N G u⟩
  obtain ⟨e, he, hj⟩ :=
    NajmanSupersingular.YOneModel.exists_extending_automorphism_of_isSmoothCurveOver (K := ℚ) j d
  exact ⟨e, he.comp_over, hj⟩

/-- The diamond of a retained unit on the fixed rational projective modular curve. -/
def rationalCurveDiamond (u : (ZMod N)ˣ) : X ≅ X :=
  (exists_rationalCurveDiamond N G hd u).choose

@[reassoc]
theorem rationalCurveDiamond_over (u : (ZMod N)ˣ) :
    (rationalCurveDiamond N G hd u).hom ≫ r = r :=
  (exists_rationalCurveDiamond N G hd u).choose_spec.1

@[reassoc]
theorem rationalOpenInclusion_diamond (u : (ZMod N)ˣ) :
    j ≫ (rationalCurveDiamond N G hd u).hom = (rationalOpenDiamond N G u).hom ≫ j :=
  (exists_rationalCurveDiamond N G hd u).choose_spec.2

variable {M p : ℕ} [NeZero M] [Fact p.Prime] (hNM : N ∣ M) (hM : 4 ≤ M) (hpM : ¬ p ∣ M)

local notation "H" => G.comap (reduceGL hNM)
local notation "η" => Spec.algebraMap (DVR p) ℚ
local notation "e" => rationalOpenComparison N G hNM hM

/-- The integral model at a prime and a chosen prime-to-p fine presentation. -/
abbrev goodModel : Scheme := arithmeticXG M p H hpM hM

/-- The structure morphism of the good-prime integral model. -/
abbrev goodModelStructure : goodModel N G hNM hM hpM ⟶ Spec (.of (DVR p)) :=
  arithmeticXGStructure M p H hpM hM

local notation "f" => goodModelStructure N G hNM hM hpM

abbrev goodGenericFibre : Scheme := pullback η f

abbrev goodGenericStructure : goodGenericFibre N G hNM hM hpM ⟶ S :=
  pullback.fst η f

local notation "Y" => goodGenericFibre N G hNM hM hpM
local notation "t" => goodGenericStructure N G hNM hM hpM
local notation "i" => rationalCoarseToGeneric M p H hpM hM

private theorem goodGenericOpen_over : (e).hom ≫ i ≫ t = s := by
  rw [rationalCoarseToGeneric_over, rationalOpenComparison_over]

include hd in
private theorem exists_goodGenericIso :
    ∃ a : X ≅ Y, a.hom ≫ t = r ∧ j ≫ a.hom = (e).hom ≫ i := by
  let _ : Scheme.Over Y S := ⟨t⟩
  let _ : Fact ((fixedSubgroup N G).map Matrix.GeneralLinearGroup.det = ⊤) :=
    ⟨fixedSubgroup_fullDeterminant N G hd⟩
  have hdH : Subgroup.map Matrix.GeneralLinearGroup.det H = ⊤ :=
    Paper63Standalone34.liftSubgroup_fullDeterminant hNM G hd
  have hProps := Paper63Standalone34.rationalGenericCurveProperties M p H hpM hM hdH
  have : (goodGenericFibre N G hNM hM hpM).IsCurveOver ℚ := hProps.1
  have : IsRegular Y := hProps.2
  have : IsOpenImmersion i := Paper63Standalone34.rationalCoarseToGeneric_isOpenImmersion M p H hpM hM
  let v := (e).hom ≫ i
  have : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion ((e).hom ≫ i))
  have hv : v ≫ (Y ↘ S) = s := by
    exact (Category.assoc (e).hom i t).trans (goodGenericOpen_over N G hNM hM hpM)
  let a := rationalXGIsoOfOpen (fixedLevel N) (fixedSubgroup N G) (fixedLevel_fine N) v hv
  have ha : a.hom.IsOver S := by
    dsimp [a, rationalXGIsoOfOpen]
    infer_instance
  exact ⟨a, ha.comp_over, rationalXGOpen_comp_isoOfOpen (fixedLevel N) (fixedSubgroup N G)
    (fixedLevel_fine N) v hv⟩

/-- The fixed rational projective curve is the generic fibre of every prime-to-p
fine presentation of the retained subgroup at a good prime. -/
def goodGenericIso : X ≅ Y :=
  (exists_goodGenericIso N G hd hNM hM hpM).choose

@[reassoc]
theorem goodGenericIso_over : (goodGenericIso N G hd hNM hM hpM).hom ≫ t = r :=
  (exists_goodGenericIso N G hd hNM hM hpM).choose_spec.1

@[reassoc]
theorem goodGenericIso_open :
    j ≫ (goodGenericIso N G hd hNM hM hpM).hom = (e).hom ≫ i :=
  (exists_goodGenericIso N G hd hNM hM hpM).choose_spec.2

/-- The scalar p is invertible at the retained level of a good prime. -/
abbrev retainedPrimeUnit (hpN : ¬ p ∣ N) : (ZMod N)ˣ :=
  ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN)

omit [NeZero N] [NeZero M] in
private theorem fineUnit_reduces (hpN : ¬ p ∣ N) :
    ZMod.unitsMap hNM (Paper63Standalone34.u M p hpM) = retainedPrimeUnit N (p := p) hpN :=
  unitsMap_unitOfCoprime N hNM ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpM)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN)

/-- Under the generic-fibre comparison, the retained scalar p on the fixed rational curve
is the generic fibre of the arithmetic diamond at the chosen prime-to-p presentation. -/
@[reassoc]
theorem goodGenericIso_diamond (hpN : ¬ p ∣ N) :
    (rationalCurveDiamond N G hd (retainedPrimeUnit N (p := p) hpN)).hom ≫
      (goodGenericIso N G hd hNM hM hpM).hom =
      (goodGenericIso N G hd hNM hM hpM).hom ≫ (Paper63Standalone34.rationalDiamond M p H hpM hM).hom := by
  let u := retainedPrimeUnit N (p := p) hpN
  let a := goodGenericIso N G hd hNM hM hpM
  let d := rationalCurveDiamond N G hd u
  let δ := Paper63Standalone34.rationalDiamond M p H hpM hM
  let δ₀ := rationalCoarseScalarDiamond H hM (Paper63Standalone34.u M p hpM)
  have ha : a.hom ≫ t = r := goodGenericIso_over N G hd hNM hM hpM
  have hj : j ≫ a.hom = (e).hom ≫ i := goodGenericIso_open N G hd hNM hM hpM
  have hProper : IsProper f := arithmeticXG_proper M p H hpM hM
  have : IsProper t := inferInstanceAs (IsProper (pullback.fst η f))
  have : IsIntegral X := rationalCurve_integral N G hd
  refine ext_of_isDominant_of_isSeparated t ?_ j ?_
  · change (d.hom ≫ a.hom) ≫ t = (a.hom ≫ δ.hom) ≫ t
    rw [Category.assoc, ha, rationalCurveDiamond_over, Category.assoc,
      Paper63Standalone34.rationalDiamond_over, ha]
  · have hδ : i ≫ δ.hom = δ₀.hom ≫ i :=
      Paper63Standalone34.rationalDiamond_on_coarse M p H hpM hM
    have hu : (rationalOpenDiamond N G u).hom ≫ (e).hom = (e).hom ≫ δ₀.hom :=
      rationalOpenComparison_diamond N G hNM hM u (Paper63Standalone34.u M p hpM)
        (fineUnit_reduces N hNM hpM hpN)
    change j ≫ d.hom ≫ a.hom = j ≫ a.hom ≫ δ.hom
    calc
      _ = (rationalOpenDiamond N G u).hom ≫ (e).hom ≫ i := by
        rw [rationalOpenInclusion_diamond_assoc, hj]
      _ = (e).hom ≫ δ₀.hom ≫ i := by
        rw [← Category.assoc, hu, Category.assoc]
      _ = j ≫ a.hom ≫ δ.hom := by rw [← hδ, ← Category.assoc, ← hj, Category.assoc]

#print axioms rationalCurve_projective
#print axioms rationalCurveDiamond_over
#print axioms rationalOpenInclusion_diamond
#print axioms goodGenericIso_over
#print axioms goodGenericIso_open
#print axioms goodGenericIso_diamond

end
end Paper63RetainedCanonical
