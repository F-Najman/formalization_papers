import Paper63Standalone32Open
import Theorem11AgreementFrobenius
import Theorem12GammaOneIndex

/-! # Paper 63, Lemma 3.2 on the geometric proper curve X₁(N) -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom
open NajmanSupersingular NajmanSupersingular.YOneModel SectionFive SectionFive.GoodPrime
open TheoremTwelve CongruenceSubgroup

namespace Paper63.GammaOne

noncomputable section

variable (p N : ℕ) [Fact p.Prime] [NeZero N] (hgood : ¬ p ∣ N)

local notation "F" => ZMod p
local notation "Ω" => AlgebraicClosure (ZMod p)
local notation "g" => Spec.algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
local notation "c₀" => specialStructure p N hgood
local notation "i₀" => specialOpen p N hgood

local instance : DecidableEq Ω := Classical.decEq Ω

/-- The projective good-prime fibre over the algebraic closure of the prime field. -/
abbrev geometricSpecialCurve := pullback c₀ g

abbrev geometricSpecialStructure : geometricSpecialCurve p N hgood ⟶ baseField Ω :=
  pullback.snd c₀ g

local notation "C" => geometricSpecialCurve p N hgood
local notation "c" => geometricSpecialStructure p N hgood

private theorem specialOpen_over :
    i₀ ≫ c₀ = structureMap N F :=
  fieldFibreOpen_comp p N hgood (reduction p) (level_nonzero_residue p N hgood)

/-- The geometric fine moduli open on the canonical arithmetic compactification. -/
def geometricFineOpen : geometricCurve N Ω ⟶ C :=
  pullback.lift (baseChangeProjection N g ≫ i₀) (structureMap N Ω) (by
    rw [Category.assoc, specialOpen_over, baseChangeProjection_over])

@[reassoc (attr := simp)]
theorem geometricFineOpen_over :
    geometricFineOpen p N hgood ≫ c = structureMap N Ω :=
  pullback.lift_snd _ _ _

private theorem geometricFineOpen_isOpenImmersion (hN : 4 ≤ N) :
    IsOpenImmersion (geometricFineOpen p N hgood) := by
  let a : Over.mk (structureMap N F) ⟶ Over.mk c₀ :=
    Over.homMk i₀ (specialOpen_over p N hgood)
  let b := ((Over.pullback g).map a).left
  have : IsOpenImmersion i₀ := fieldFibreOpen_isOpenImmersion p N hgood (reduction p)
    hN (level_nonzero_residue p N hgood)
  have : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (Over.isPullback_pullback_map_left g a).flip (inferInstanceAs (IsOpenImmersion i₀))
  let e := (isPullback_baseChangeProjection N g).isoPullback
  have hf : b ≫ pullback.fst c₀ g = pullback.fst (structureMap N F) g ≫ i₀ := by
    simp [b, a]
  have hs : b ≫ c = pullback.snd (structureMap N F) g := Over.w ((Over.pullback g).map a)
  have he : geometricFineOpen p N hgood = e.hom ≫ b := by
    apply pullback.hom_ext
    · rw [geometricFineOpen, pullback.lift_fst, Category.assoc, hf, ← Category.assoc]
      rw [(isPullback_baseChangeProjection N g).isoPullback_hom_fst]
    · rw [geometricFineOpen, pullback.lift_snd, Category.assoc, hs]
      exact (isPullback_baseChangeProjection N g).isoPullback_hom_snd.symm
  rw [he]
  infer_instance

private theorem primeField_card : Nat.card F = p := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- The geometric base change of the second power of prime Frobenius on the proper model. -/
def squaredFrobenius : C ⟶ C :=
  primeGeometricFrobeniusIterate c₀ g (primeField_card p) 2

private theorem geometricFineOpen_frobenius :
    frobeniusPower N Ω p 2 ≫ geometricFineOpen p N hgood =
      geometricFineOpen p N hgood ≫ squaredFrobenius p N hgood := by
  apply pullback.hom_ext
  · simp only [geometricFineOpen, squaredFrobenius, Category.assoc, pullback.lift_fst,
      primeGeometricFrobeniusIterate_fst]
    rw [← Category.assoc (frobeniusPower N Ω p 2), frobeniusPower_isBaseChange_of_primeCard
      N g p (primeField_card p) 2, Category.assoc,
      Scheme.iterateFrobenius_naturality _ (Scheme.natCast_eq_zero_of_hom c₀
        (Scheme.natCast_spec_eq_zero (CommRingCat.of F))) i₀ 2]
    simp only [← Category.assoc, pullback.lift_fst]
  · simp only [geometricFineOpen, squaredFrobenius, Category.assoc, pullback.lift_snd,
      primeGeometricFrobeniusIterate_snd, frobeniusPower_over]

/-- A geometric point of the proper curve is supersingular if it lies in the fine moduli
open and the elliptic curve it represents is supersingular. -/
abbrev SupersingularPoints :=
  {x : baseField Ω ⟶ C // x ≫ c = 𝟙 _ ∧
    ∃ y : SupersingularOpenPoints (K := Ω) (N := N) p,
      y.val ≫ geometricFineOpen p N hgood = x}

set_option backward.isDefEq.respectTransparency false in
/-- The fine open identifies its intrinsic supersingular points with the full proper locus. -/
def supersingularOpenEquivProper (hN : 4 ≤ N) :
    SupersingularOpenPoints (K := Ω) (N := N) p ≃ SupersingularPoints p N hgood := by
  have := geometricFineOpen_isOpenImmersion p N hgood hN
  refine Equiv.ofBijective (fun x ↦ ⟨x.val ≫ geometricFineOpen p N hgood, ?_, x, rfl⟩) ⟨?_, ?_⟩
  · rw [Category.assoc, geometricFineOpen_over, x.property.1]
  · intro x y he
    exact Subtype.ext ((cancel_mono (geometricFineOpen p N hgood)).mp (congrArg Subtype.val he))
  · rintro ⟨x, _, y, rfl⟩
    exact ⟨y, rfl⟩

include hgood in
omit [NeZero N] in
private theorem level_ne_zero_geometric : (N : Ω) ≠ 0 :=
  (not_congr (CharP.cast_eq_zero_iff Ω p N)).mpr hgood

include hgood in
private theorem openCount (hN : 4 ≤ N) :
    (Nat.card (SupersingularOpenPoints (K := Ω) (N := N) p) : ℚ) =
      ((p : ℚ) - 1) * primitiveCount N / 24 :=
  card_supersingularOpenPoints p (level_ne_zero_geometric p N hgood) hN

include hgood in
private theorem nonempty_fineOpen (hN : 4 ≤ N) : Nonempty (geometricCurve N Ω) := by
  let S := SupersingularOpenPoints (K := Ω) (N := N) p
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hNpos := primitiveCount_pos (n := N) (by omega)
  have hpos : (0 : ℚ) < Nat.card S := (openCount p N hgood hN).symm ▸ (by positivity)
  have : Finite S := Nat.finite_of_card_ne_zero (fun h ↦ by
    rw [h, Nat.cast_zero] at hpos
    exact hpos.false)
  obtain ⟨x⟩ := Finite.card_pos_iff.mp (by exact_mod_cast hpos : 0 < Nat.card S)
  exact ⟨x.val (IsLocalRing.closedPoint Ω)⟩

private def fineCharacteristicDiamond (hN : 4 ≤ N) : geometricCurve N Ω ≅ geometricCurve N Ω :=
  diamondIso (baseField Ω) hN p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgood)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_characteristicDiamond (hN : 4 ≤ N) :
    ∃ τ : C ≅ C, τ.hom ≫ c = c ∧
      geometricFineOpen p N hgood ≫ τ.hom = (fineCharacteristicDiamond p N hgood hN).hom ≫ geometricFineOpen p N hgood := by
  let U := geometricCurve N Ω
  let i := geometricFineOpen p N hgood
  have := geometricFineOpen_isOpenImmersion p N hgood hN
  obtain ⟨hS, hP, hI⟩ := gammaOne_model_good N p hN hgood
  have : SmoothOfRelativeDimension 1 c := inferInstance
  have : IsProper c := inferInstance
  have : GeometricallyIntegral c := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : Nonempty U := nonempty_fineOpen p N hgood hN
  have : IsIntegral U := AlgebraicGeometry.isIntegral_of_isOpenImmersion i
  let : (C).Over (baseField Ω) := ⟨c⟩
  let : U.Over (baseField Ω) := ⟨structureMap N Ω⟩
  have : IsProper (C ↘ baseField Ω) := inferInstanceAs (IsProper c)
  have : SmoothOfRelativeDimension 1 (C ↘ baseField Ω) := inferInstanceAs (SmoothOfRelativeDimension 1 c)
  have : (C).IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
  have : Smooth (C ↘ baseField Ω) := SmoothOfRelativeDimension.smooth 1 _
  have : i.IsOver (baseField Ω) := ⟨geometricFineOpen_over p N hgood⟩
  have : (fineCharacteristicDiamond p N hgood hN).hom.IsOver (baseField Ω) :=
    ⟨(diamondFamilyIso (baseField Ω) hN p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgood)).hom.base_structureMap⟩
  obtain ⟨τ, hτ, he⟩ := exists_extending_automorphism_of_isSmoothCurveOver (K := Ω) i (fineCharacteristicDiamond p N hgood hN)
  exact ⟨τ, hτ.comp_over, he⟩

/-- The characteristic diamond on the proper modular curve, extending multiplication
of the marking by `p` on its fine moduli open. -/
def characteristicDiamond (hN : 4 ≤ N) : C ≅ C :=
  (exists_characteristicDiamond p N hgood hN).choose

theorem characteristicDiamond_on_open (hN : 4 ≤ N) :
    geometricFineOpen p N hgood ≫ (characteristicDiamond p N hgood hN).hom =
      (fineCharacteristicDiamond p N hgood hN).hom ≫ geometricFineOpen p N hgood :=
  (exists_characteristicDiamond p N hgood hN).choose_spec.2

theorem characteristicDiamond_over (hN : 4 ≤ N) :
    (characteristicDiamond p N hgood hN).hom ≫ c = c :=
  (exists_characteristicDiamond p N hgood hN).choose_spec.1

theorem agree_on_supersingularPoints (hN : 4 ≤ N) (x : SupersingularPoints p N hgood) :
    x.val ≫ squaredFrobenius p N hgood =
      x.val ≫ (characteristicDiamond p N hgood hN).hom := by
  obtain ⟨y, hy⟩ := x.property.2
  let i := geometricFineOpen p N hgood
  let δ := fineCharacteristicDiamond p N hgood hN
  have ha : y.val ≫ frobeniusPower N Ω p 2 = y.val ≫ δ.hom :=
    frobeniusSquared_eq_diamond_at_supersingularPoint N Ω p hN
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgood) y.val y.property.1 y.property.2
  rw [← hy]
  calc
    (y.val ≫ i) ≫ squaredFrobenius p N hgood = (y.val ≫ frobeniusPower N Ω p 2) ≫ i := by
      simp only [i, Category.assoc, geometricFineOpen_frobenius]
    _ = (y.val ≫ δ.hom) ≫ i := congrArg (· ≫ i) ha
    _ = (y.val ≫ i) ≫ (characteristicDiamond p N hgood hN).hom := by
      simp only [i, δ, Category.assoc, characteristicDiamond_on_open]

theorem card_supersingularPoints (hN : 4 ≤ N) :
    (Nat.card (SupersingularPoints p N hgood) : ℚ) =
      ((p : ℚ) - 1) * Theorem12.modularIndex (Gamma1 N) / 12 := by
  rw [← Nat.card_congr (supersingularOpenEquivProper p N hgood hN), openCount p N hgood hN,
    ← gammaOneJordanIndex_eq_modularIndex N hN, gammaOneJordanIndex]
  have hJordan : (ArithmeticFunction.jordanTotient 2 N : ℚ) = (primitiveCount N : ℚ) := by
    exact_mod_cast (primitiveCount_eq_jordanTotient (n := N) (by omega)).symm
  rw [hJordan]
  ring

end
end Paper63.GammaOne

namespace Paper63

open GammaOne

/-- Lemma 3.2 of version 1 for every tame level `N ≥ 5`, on the entire supersingular
locus of the geometric good-prime compactification. -/
theorem paper63_lemma32 (N p : ℕ) [Fact p.Prime] (hN : 5 ≤ N) (hgood : ¬ p ∣ N) :
    letI : NeZero N := ⟨by omega⟩
    (Nat.card (SupersingularPoints p N hgood) : ℚ) =
        ((p : ℚ) - 1) * Theorem12.modularIndex (Gamma1 N) / 12 ∧
      ∀ x : SupersingularPoints p N hgood,
        x.val ≫ squaredFrobenius p N hgood =
          x.val ≫ (characteristicDiamond p N hgood (by omega)).hom := by
  let : NeZero N := ⟨by omega⟩
  exact ⟨card_supersingularPoints p N hgood (by omega),
    agree_on_supersingularPoints p N hgood (by omega)⟩

end Paper63

#print axioms Paper63.GammaOne.supersingularOpenEquivProper
#print axioms Paper63.GammaOne.characteristicDiamond_on_open
#print axioms Paper63.paper63_lemma32
