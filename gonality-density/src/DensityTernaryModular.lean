import SupersingularGonality
import Lemma43Intersection
import SurfaceFrobeniusProjection
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

section

/-!
# Characteristic-three Frobenius agreement at the levels 37·2^k
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj EllipticCurveGeom WeierstrassCurve
open scoped BigOperators

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

universe u

section FiniteFieldFrobenius

variable (N : ℕ) [NeZero N] {K L : Type u} [Field K] [Field L]
  (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
  (g : baseField K ⟶ baseField L)

/-- On the fine modular curve over a field of cardinality `p^e`, the geometric `e`-th Frobenius is
the finite-field Frobenius used by the surface intersection argument. -/
theorem frobeniusPower_eq_qPowerFrobenius (e : ℕ) (he : Nat.card L = p ^ e) :
    frobeniusPower N L p e =
      Scheme.qPowerFrobenius L (structureMap N L) e he := by
  have hb := Scheme.iterateFrobenius_spec_eq_id L e he
  let hL := Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of L)
  let hY := Scheme.natCast_eq_zero_of_hom (structureMap N L) hL
  let hProd := Scheme.natCast_eq_zero_of_hom
    (prod.fst : baseField L ⨯ universalY.{u} N ⟶ baseField L) hL
  have h := Scheme.iterateFrobenius_naturality (p := p) hY hProd
    (productIso N (baseField L)).hom e
  rw [Scheme.qPowerFrobenius_eq_iterated]
  apply (cancel_mono (productIso N (baseField L)).hom).mp
  apply prod.hom_ext
  · simp only [Category.assoc, productIso_hom_fst, frobeniusPower_over]
    rw [Scheme.iterateFrobenius_naturality hY hL (structureMap N L) e,
      hb, Category.comp_id]
  · rw [Category.assoc, productIso_hom_snd, Category.assoc, productIso_hom_snd,
      frobeniusPower_forgetBase, ← productIso_hom_snd, ← reassoc_of% h]

/-- The characteristic-power Frobenius used for modular supersingular points corresponds
under the Cartesian model comparison to the Frobenius in Section 4. -/
theorem frobeniusPower_comp_isoPullback_eq_baseChangedFrobenius
    (e : ℕ) (he : Nat.card L = p ^ e) :
    let φ := (isPullback_baseChangeProjection N g).isoPullback
    frobeniusPower N K p e ≫ φ.hom =
      φ.hom ≫ GonalityDensity.baseChangedFrobenius g e he (structureMap N L) := by
  dsimp only
  have h₁ := (isPullback_baseChangeProjection N g).isoPullback_hom_fst
  have h₂ := (isPullback_baseChangeProjection N g).isoPullback_hom_snd
  apply pullback.hom_ext
  · simp only [Category.assoc, h₁, reassoc_of% h₁, GonalityDensity.baseChangedFrobenius_fst]
    rw [frobeniusPower_comp_baseChangeProjection, frobeniusPower_eq_qPowerFrobenius N p e he]
  · simp only [Category.assoc, h₂, GonalityDensity.baseChangedFrobenius_snd, frobeniusPower_over]

end FiniteFieldFrobenius

section Tower

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The geometric base of the characteristic-three special fibre. -/
abbrev TernaryGeom := AlgebraicClosure (ZMod 3)

/-- The field with nine elements used to present the `q=9` base-changed Frobenius. -/
abbrev TernaryNine := GaloisField 3 2

local instance : CharP TernaryGeom 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) TernaryGeom).injective 3

private theorem two_ne_zero_geom : (2 : TernaryGeom) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using
    (not_congr (CharP.cast_eq_zero_iff TernaryGeom 3 2)).mpr (by decide)

local instance : NeZero (2 : TernaryGeom) := ⟨two_ne_zero_geom⟩

theorem ternaryNine_card : Nat.card TernaryNine = 3 ^ 2 :=
  GaloisField.card 3 2 (by decide)

def ternaryBaseChange : baseField TernaryGeom ⟶ baseField TernaryNine :=
  Spec.map (CommRingCat.ofHom (IsAlgClosed.lift :
    TernaryNine →ₐ[ZMod 3] TernaryGeom).toRingHom)

abbrev towerLevel (k : ℕ) := 37 * 2 ^ (k + 1)

instance (k : ℕ) : NeZero (towerLevel k) :=
  ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))⟩

theorem towerLevel_ge_four (k : ℕ) : 4 ≤ towerLevel k :=
  (show 4 ≤ 37 by decide).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))

theorem towerLevel_coprime_three (k : ℕ) : Nat.Coprime 3 (towerLevel k) :=
  (show Nat.Coprime 3 37 by decide).mul_right ((show Nat.Coprime 3 2 by decide).pow_right _)

theorem towerLevel_nonzero_char_three (k : ℕ) (F : Type*) [Field F] [CharP F 3] :
    (towerLevel k : F) ≠ 0 :=
  (not_congr (CharP.cast_eq_zero_iff F 3 (towerLevel k))).mpr
    (Nat.prime_three.coprime_iff_not_dvd.mp (towerLevel_coprime_three k))

theorem jordanTotient_towerLevel (k : ℕ) :
    ArithmeticFunction.jordanTotient 2 (towerLevel k) = (4104 : ℤ) * 4 ^ k := by
  have hpow : (ArithmeticFunction.jordanTotient 2 (2 ^ (k + 1)) : ℚ) = 3 * 4 ^ k := by
    rw [ArithmeticFunction.jordanTotient_eq_prod (R := ℚ) _ (pow_ne_zero _ (by decide)),
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton,
      Nat.cast_pow]
    norm_num [pow_succ, pow_mul]
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
    ring
  have hp : ArithmeticFunction.jordanTotient 2 (2 ^ (k + 1)) = (3 : ℤ) * 4 ^ k := by
    exact_mod_cast hpow
  have hc := (show Nat.Coprime 37 2 by decide).pow_right (k + 1)
  change ArithmeticFunction.jordanTotient 2 (37 * 2 ^ (k + 1)) = _
  rw [(ArithmeticFunction.isMultiplicative_jordanTotient 2).map_mul_of_coprime hc,
    ArithmeticFunction.jordanTotient_apply_prime 2 (show Nat.Prime 37 by decide), hp]
  norm_num
  ring

/-- The actual marked points on the fine modular scheme contributed by the unique
supersingular elliptic class in characteristic three. -/
abbrev ternaryAgreementPoints (k : ℕ) :=
  gammaOneClassifiedPoints (ternarySupersingular TernaryGeom)
    (towerLevel_nonzero_char_three k TernaryGeom) (towerLevel_ge_four k)

theorem card_ternaryAgreementPoints (k : ℕ) :
    Nat.card (ternaryAgreementPoints k) = 342 * 4 ^ k := by
  have h := card_ternarySupersingularGammaOne
    (towerLevel_nonzero_char_three k TernaryGeom) (towerLevel_ge_four k)
  change (Nat.card (ternaryAgreementPoints k) : ℚ) = _ at h
  rw [jordanTotient_towerLevel] at h
  have hq : (Nat.card (ternaryAgreementPoints k) : ℚ) = ((342 * 4 ^ k : ℕ) : ℚ) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast hq

instance (k : ℕ) : Finite (ternaryAgreementPoints k) :=
  Nat.finite_of_card_ne_zero (by rw [card_ternaryAgreementPoints]; positivity)

def ternarySection (k : ℕ) (x : ternaryAgreementPoints k) :
    baseField TernaryGeom ⟶ geometricCurve (towerLevel k) TernaryGeom := x.val

theorem ternarySection_over (k : ℕ) (x : ternaryAgreementPoints k) :
    ternarySection k x ≫ structureMap (towerLevel k) TernaryGeom = 𝟙 _ := by
  obtain ⟨α, hα⟩ := x.property
  change x.val ≫ _ = _
  rw [← hα]
  exact ((ModuliProblem.gammaOneRepresentableBy
    (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
      (towerLevel_nonzero_char_three k TernaryGeom))
    (towerLevel_ge_four k)).homEquiv.symm α).base_structureMap

theorem ternaryDiamondAgreement (k : ℕ) (x : ternaryAgreementPoints k) :
    ternarySection k x ≫ frobeniusPower (towerLevel k) TernaryGeom 3 2 =
      ternarySection k x ≫ (diamondIso (baseField TernaryGeom)
        (towerLevel_ge_four k) 3 (towerLevel_coprime_three k)).hom := by
  classical
  obtain ⟨α, hα⟩ := x.property
  let W := ternarySupersingular TernaryGeom
  let e : (weierstrassEllObj W ⟶ levelFamily (towerLevel k) (baseField TernaryGeom)) ≃
      (ModuliProblem.gammaOne (baseField TernaryGeom) (towerLevel k)).obj
        (Opposite.op (weierstrassEllObj W)) :=
    (ModuliProblem.gammaOneRepresentableBy
      (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
        (towerLevel_nonzero_char_three k TernaryGeom)) (towerLevel_ge_four k)).homEquiv
  let f := e.symm α
  let P := gammaOneEquivExactOrder W (towerLevel k)
    (towerLevel_nonzero_char_three k TernaryGeom) α
  have hf : pullbackMarked (baseField TernaryGeom) f = geomPoint TernaryGeom W P.val := by
    have h := ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv
      (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
        (towerLevel_nonzero_char_three k TernaryGeom)) (towerLevel_ge_four k) f
    change (ModuliProblem.gammaOneEquiv (weierstrassEllObj W) (e f)).val = _ at h
    rw [show e f = α from e.apply_symm_apply α] at h
    exact (EllipticCurveGeom.pointsPullback_comp _ _ _ _ _).symm.trans
      (h.symm.trans (by
        change _ = W.toEllipticCurveGeomPointsMulEquiv.symm
          (W.toEllipticCurveGeomPointsMulEquiv _)
        exact (W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply _).symm))
  change x.val ≫ _ = x.val ≫ _
  rw [← hα]
  exact frobeniusSquared_eq_diamond_at_classifiedPoint (towerLevel k) TernaryGeom 3
    (towerLevel_ge_four k) (towerLevel_coprime_three k)
    (ternarySupersingular_isSupersingular TernaryGeom) P.val P.property f hf

/-- The fine modular model over the nine-element field, presented over the geometric base as
in the product intersection argument. -/
abbrev ternaryPullback (k : ℕ) :=
  pullback (structureMap (towerLevel k) TernaryNine) ternaryBaseChange

def ternaryComparison (k : ℕ) :
    geometricCurve (towerLevel k) TernaryGeom ≅ ternaryPullback k :=
  (isPullback_baseChangeProjection (towerLevel k) ternaryBaseChange).isoPullback

def ternaryDensitySection (k : ℕ) (x : ternaryAgreementPoints k) :
    baseField TernaryGeom ⟶ ternaryPullback k :=
  ternarySection k x ≫ (ternaryComparison k).hom

def ternaryDensityDiamond (k : ℕ) : ternaryPullback k ≅ ternaryPullback k :=
  ((ternaryComparison k).symm.trans (diamondIso (baseField TernaryGeom)
    (towerLevel_ge_four k) 3 (towerLevel_coprime_three k))).trans (ternaryComparison k)

abbrev ternaryDensityFrobenius (k : ℕ) : ternaryPullback k ⟶ ternaryPullback k :=
  GonalityDensity.baseChangedFrobenius ternaryBaseChange 2 ternaryNine_card
    (structureMap (towerLevel k) TernaryNine)

private theorem ternaryComparison_over (k : ℕ) :
    (ternaryComparison k).hom ≫ pullback.snd _ ternaryBaseChange =
      structureMap (towerLevel k) TernaryGeom :=
  (isPullback_baseChangeProjection (towerLevel k) ternaryBaseChange).isoPullback_hom_snd

theorem ternaryDensitySection_over (k : ℕ) (x : ternaryAgreementPoints k) :
    ternaryDensitySection k x ≫ pullback.snd _ ternaryBaseChange = 𝟙 _ := by
  rw [ternaryDensitySection, Category.assoc, ternaryComparison_over, ternarySection_over]

theorem ternaryDensityDiamond_over (k : ℕ) :
    (ternaryDensityDiamond k).hom ≫ pullback.snd _ ternaryBaseChange =
      pullback.snd _ ternaryBaseChange := by
  have h := (diamondFamilyIso (baseField TernaryGeom)
    (towerLevel_ge_four k) 3 (towerLevel_coprime_three k)).hom.base_structureMap
  have he : (ternaryComparison k).inv ≫ structureMap (towerLevel k) TernaryGeom =
      pullback.snd _ ternaryBaseChange := by
    rw [← ternaryComparison_over k, Iso.inv_hom_id_assoc]
  change (ternaryComparison k).inv ≫
    (diamondIso (baseField TernaryGeom)
      (towerLevel_ge_four k) 3 (towerLevel_coprime_three k)).hom ≫
    (ternaryComparison k).hom ≫ pullback.snd _ ternaryBaseChange = _
  rw [ternaryComparison_over]
  change (ternaryComparison k).inv ≫
    (diamondFamilyIso (baseField TernaryGeom)
      (towerLevel_ge_four k) 3 (towerLevel_coprime_three k)).hom.base ≫
    structureMap (towerLevel k) TernaryGeom = _
  rw [h, he]

theorem ternaryDensityAgreement (k : ℕ) (x : ternaryAgreementPoints k) :
    ternaryDensitySection k x ≫ ternaryDensityFrobenius k =
      ternaryDensitySection k x ≫ (ternaryDensityDiamond k).hom := by
  have h := frobeniusPower_comp_isoPullback_eq_baseChangedFrobenius
    (towerLevel k) 3 ternaryBaseChange 2 ternaryNine_card
  change frobeniusPower (towerLevel k) TernaryGeom 3 2 ≫ (ternaryComparison k).hom =
    (ternaryComparison k).hom ≫ ternaryDensityFrobenius k at h
  rw [ternaryDensitySection, Category.assoc, ← h, ← Category.assoc, ternaryDiamondAgreement]
  simp [ternaryDensityDiamond, Category.assoc]

theorem ternaryDensitySections_distinct (k : ℕ) :
    Function.Injective fun x : ternaryAgreementPoints k ↦
      ternaryDensitySection k x (IsLocalRing.closedPoint TernaryGeom) := by
  intro x y hxy
  let f : ternaryPullback k ⟶ baseField TernaryGeom := pullback.snd _ ternaryBaseChange
  have h₁ : ternaryDensitySection k x ≫ f = 𝟙 _ := ternaryDensitySection_over k x
  have h₂ : ternaryDensitySection k y ≫ f = 𝟙 _ := ternaryDensitySection_over k y
  have : IsIso (f.residueFieldMap (ternaryDensitySection k x (IsLocalRing.closedPoint TernaryGeom))) :=
    isIso_residueFieldMap_of_section h₁ _
  have h := hom_ext_of_isIso_residueFieldMap (f := f) (h₁.trans h₂.symm) hxy
  have h' := (cancel_mono (ternaryComparison k).hom).mp h
  exact Subtype.ext h'

/-- The same Frobenius has degree nine on the geometric fine modular model, even without a
geometric integrality hypothesis, since the morphism is finite flat of constant rank nine. -/
theorem ternaryDensityFrobenius_finite_flat_rank (k : ℕ) :
    IsFinite (ternaryDensityFrobenius k) ∧ Flat (ternaryDensityFrobenius k) ∧
      ∀ y, (ternaryDensityFrobenius k).finrank y = 9 := by
  have : SmoothOfRelativeDimension 1 (structureMap (towerLevel k) TernaryNine) :=
    EllObj.smoothOfRelativeDimension_one_yOne_structureMap (baseField TernaryNine) (towerLevel k)
      (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
        (towerLevel_nonzero_char_three k TernaryNine)) (towerLevel_ge_four k)
  have he : ternaryDensityFrobenius k = GonalityDensity.geometricQPowerFrobenius
      (structureMap (towerLevel k) TernaryNine) ternaryBaseChange 2 ternaryNine_card := by
    apply pullback.hom_ext
    · simp [GonalityDensity.geometricQPowerFrobenius]
    · simp
  rw [he]
  simpa only [ternaryNine_card, pow_one, show (3 : ℕ) ^ 2 = 9 by decide] using
    (GonalityDensity.geometricQPowerFrobenius_finite_flat_rank (structureMap (towerLevel k) TernaryNine)
      ternaryBaseChange 3 1 2 ternaryNine_card)

end Tower

#print axioms frobeniusPower_comp_isoPullback_eq_baseChangedFrobenius
#print axioms card_ternaryAgreementPoints
#print axioms ternaryDensityAgreement
#print axioms ternaryDensitySections_distinct
#print axioms ternaryDensityFrobenius_finite_flat_rank

end

end YOneModel
end NajmanSupersingular
end

section

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular
namespace YOneModel

universe u
variable {K : Type u} [Field K] {U X : Scheme.{u}}
  [IsIntegral U] [IsIntegral X] [U.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))]

/-- An automorphism of a dense open of an integral proper curve extends to the curve
when the curve's local rings are valuation rings. -/
theorem exists_extending_automorphism
    (i : U ⟶ X) [IsOpenImmersion i] [i.IsOver (Spec (.of K))]
    (D : U ≅ U) [D.hom.IsOver (Spec (.of K))]
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    ∃ D' : X ≅ X, D'.hom.IsOver (Spec (.of K)) ∧ i ≫ D'.hom = D.hom ≫ i := by
  let e : X.functionField ≃ₐ[K] U.functionField :=
    AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap K)
  let a : U.functionField ≃ₐ[K] U.functionField :=
    AlgEquiv.ofRingEquiv (f := D.hom.functionFieldEquiv) (D.hom.functionFieldMap_algebraMap K)
  let A := (e.trans a).trans e.symm
  let D' := Scheme.isoOfFunctionFieldAlgEquiv hX hX A
  refine ⟨D', inferInstance, ?_⟩
  apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of K))
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp]
  change CommRingCat.ofHom ((Scheme.homOfFunctionFieldAlgHom hX A.toAlgHom).functionFieldAlgHom K).toRingHom ≫
    i.functionFieldMap = i.functionFieldMap ≫ D.hom.functionFieldMap
  rw [Scheme.functionFieldAlgHom_homOfFunctionFieldAlgHom]
  ext x
  change e (e.symm (a (e x))) = a (e x)
  exact e.apply_symm_apply _

omit [IsIntegral X] [IsProper (X ↘ Spec (.of K))] in
/-- In particular, the diamond automorphism of a dense open extends across the boundary of
any smooth proper integral curve. -/
theorem exists_extending_automorphism_of_isSmoothCurveOver [X.IsCurveOver K]
    [Smooth (X ↘ Spec (.of K))]
    (i : U ⟶ X) [IsOpenImmersion i] [i.IsOver (Spec (.of K))]
    (D : U ≅ U) [D.hom.IsOver (Spec (.of K))] :
    ∃ D' : X ≅ X, D'.hom.IsOver (Spec (.of K)) ∧ i ≫ D'.hom = D.hom ≫ i := by
  have (y : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    isDiscreteValuationRing_stalk_of_smooth K y
  exact exists_extending_automorphism i D (Scheme.IsCurveOver.valuationRing_stalk K X)

#print axioms exists_extending_automorphism_of_isSmoothCurveOver

end YOneModel
end NajmanSupersingular
end

section

/-!
# The supersingular agreement family in a smooth proper special fibre
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular
namespace YOneModel

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (k : ℕ) {C₀ : Scheme}
  (c₀ : C₀ ⟶ baseField TernaryNine)
  (i₀ : geometricCurve (towerLevel k) TernaryNine ⟶ C₀)
  (hi₀ : i₀ ≫ c₀ = structureMap (towerLevel k) TernaryNine)

/-- The geometric base change of the open immersion into the finite-field model. -/
def ternaryOpenImmersion : ternaryPullback k ⟶ pullback c₀ ternaryBaseChange :=
  ((Over.pullback ternaryBaseChange).map (Over.homMk
    (U := Over.mk (structureMap (towerLevel k) TernaryNine)) (V := Over.mk c₀) i₀ hi₀)).left

instance [IsOpenImmersion i₀] : IsOpenImmersion (ternaryOpenImmersion k c₀ i₀ hi₀) := by
  apply MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (Over.isPullback_pullback_map_left ternaryBaseChange (Over.homMk
      (U := Over.mk (structureMap (towerLevel k) TernaryNine)) (V := Over.mk c₀) i₀ hi₀)).flip
  change IsOpenImmersion i₀
  infer_instance

@[reassoc (attr := simp)]
theorem ternaryOpenImmersion_fst :
    ternaryOpenImmersion k c₀ i₀ hi₀ ≫ pullback.fst c₀ ternaryBaseChange =
      pullback.fst _ ternaryBaseChange ≫ i₀ := by
  simp [ternaryOpenImmersion]

@[reassoc (attr := simp)]
theorem ternaryOpenImmersion_snd :
    ternaryOpenImmersion k c₀ i₀ hi₀ ≫ pullback.snd c₀ ternaryBaseChange =
      pullback.snd _ ternaryBaseChange := by
  simp [ternaryOpenImmersion]

theorem ternaryFrobenius_natural :
    ternaryDensityFrobenius k ≫ ternaryOpenImmersion k c₀ i₀ hi₀ =
      ternaryOpenImmersion k c₀ i₀ hi₀ ≫
        GonalityDensity.baseChangedFrobenius ternaryBaseChange 2 ternaryNine_card c₀ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, ternaryOpenImmersion_fst,
      GonalityDensity.baseChangedFrobenius_fst,
      GonalityDensity.baseChangedFrobenius_fst_assoc, ternaryOpenImmersion_fst_assoc]
    rw [Scheme.qPowerFrobenius_naturality TernaryNine
      (structureMap (towerLevel k) TernaryNine) c₀ i₀ 2 ternaryNine_card]
  · simp [Category.assoc]

include hi₀ in
/-- In a smooth proper integral finite-field model with the given fine dense open, actual
Frobenius and an extending diamond agree at all (342\cdot4^k) distinct geometric sections.
This is the modular supersingular input in Theorem 1.3(a) used by Theorem 1.5. -/
theorem ternaryCompactificationAgreement [IsOpenImmersion i₀]
    [IsIntegral (pullback c₀ ternaryBaseChange)] [IsProper (pullback.snd c₀ ternaryBaseChange)]
    [SmoothOfRelativeDimension 1 (pullback.snd c₀ ternaryBaseChange)] :
    ∃ D : pullback c₀ ternaryBaseChange ≅ pullback c₀ ternaryBaseChange,
      D.hom ≫ pullback.snd c₀ ternaryBaseChange = pullback.snd c₀ ternaryBaseChange ∧
      ∃ x : ternaryAgreementPoints k → (baseField TernaryGeom ⟶ pullback c₀ ternaryBaseChange),
        (∀ t, x t ≫ pullback.snd c₀ ternaryBaseChange = 𝟙 _) ∧
        Function.Injective (fun t ↦ x t (IsLocalRing.closedPoint TernaryGeom)) ∧
        ∀ t, x t ≫ GonalityDensity.baseChangedFrobenius ternaryBaseChange 2 ternaryNine_card c₀ =
          x t ≫ D.hom := by
  let C := pullback c₀ ternaryBaseChange
  let U := ternaryPullback k
  let i := ternaryOpenImmersion k c₀ i₀ hi₀
  have ht : Nonempty (ternaryAgreementPoints k) := by
    apply Finite.card_pos_iff.mp
    rw [card_ternaryAgreementPoints]
    positivity
  obtain ⟨t₀⟩ := ht
  have : Nonempty U := ⟨ternaryDensitySection k t₀ (IsLocalRing.closedPoint TernaryGeom)⟩
  have : IsIntegral U :=
    AlgebraicGeometry.isIntegral_of_isOpenImmersion i
  let _ : C.Over (baseField TernaryGeom) := ⟨pullback.snd c₀ ternaryBaseChange⟩
  let _ : U.Over (baseField TernaryGeom) := ⟨pullback.snd _ ternaryBaseChange⟩
  have : IsProper (C ↘ baseField TernaryGeom) := inferInstanceAs
    (IsProper (pullback.snd c₀ ternaryBaseChange))
  have : SmoothOfRelativeDimension 1 (C ↘ baseField TernaryGeom) := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd c₀ ternaryBaseChange))
  have : C.IsCurveOver TernaryGeom := Scheme.IsCurveOver.of_smooth TernaryGeom C
  have : Smooth (C ↘ baseField TernaryGeom) :=
    SmoothOfRelativeDimension.smooth 1 (C ↘ baseField TernaryGeom)
  have : i.IsOver (baseField TernaryGeom) := ⟨ternaryOpenImmersion_snd k c₀ i₀ hi₀⟩
  have : (ternaryDensityDiamond k).hom.IsOver (baseField TernaryGeom) :=
    ⟨ternaryDensityDiamond_over k⟩
  obtain ⟨D, hD, hd⟩ := exists_extending_automorphism_of_isSmoothCurveOver (K := TernaryGeom) i
    (ternaryDensityDiamond k)
  refine ⟨D, hD.comp_over, (fun t ↦ ternaryDensitySection k t ≫ i), ?_, ?_, ?_⟩
  · intro t
    simp only [Category.assoc]
    rw [show i ≫ pullback.snd c₀ ternaryBaseChange = pullback.snd _ ternaryBaseChange
      from ternaryOpenImmersion_snd k c₀ i₀ hi₀, ternaryDensitySection_over]
  · intro t u h
    exact ternaryDensitySections_distinct k (i.isOpenEmbedding.injective h)
  · intro t
    have hf := ternaryFrobenius_natural k c₀ i₀ hi₀
    change ternaryDensityFrobenius k ≫ i = _ at hf
    change (ternaryDensitySection k t ≫ i) ≫ _ = (ternaryDensitySection k t ≫ i) ≫ D.hom
    rw [Category.assoc, ← hf, ← Category.assoc, ternaryDensityAgreement, Category.assoc,
      Category.assoc, hd]

#print axioms ternaryCompactificationAgreement

end

end YOneModel
end NajmanSupersingular
end
