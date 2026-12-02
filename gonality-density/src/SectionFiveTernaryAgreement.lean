import DensityAbelFamilyAtThree
import DensityAbelianSpecializationDimension
import DensitySliceProjective
import ModularCanonicalThreeAgreement
import SectionFiveGeneralDegree

/-! # The characteristic-three count and threshold in Theorem 1.3(a) -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open MonoidalCategory CartesianMonoidalCategory MonObj EllipticCurveGeom WeierstrassCurve
open NajmanSupersingular NajmanSupersingular.YOneModel

namespace SectionFive

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem ternaryLevel_ne_zero (n : ℕ) (h3 : ¬ 3 ∣ n) (K : Type) [Field K]
    [CharP K 3] : (n : K) ≠ 0 :=
  (not_congr (CharP.cast_eq_zero_iff K 3 n)).mpr h3

private instance : CharP TernaryGeom 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) TernaryGeom).injective 3

private instance (K : Type) [Field K] [CharP K 3] : NeZero (2 : K) := ⟨by
  simpa only [Nat.cast_ofNat] using ternaryLevel_ne_zero 2 (by decide) K⟩

section Points

variable (n : ℕ) [NeZero n] (hn : 4 ≤ n) (h3 : ¬ 3 ∣ n)

/-- Markings on the supersingular elliptic curve in characteristic three, viewed as
distinct points of the fine modular scheme. -/
abbrev TernaryAgreementPointsOver (K : Type) [Field K] [CharP K 3] [IsAlgClosed K] :=
  gammaOneClassifiedPoints (ternarySupersingular K) (ternaryLevel_ne_zero n h3 K) hn

abbrev TernaryAgreementPoints := TernaryAgreementPointsOver n hn h3 TernaryGeom

theorem primitiveCount_eq_twelve_mul_ternaryAgreementPointsOver
    (K : Type) [Field K] [CharP K 3] [IsAlgClosed K] :
    primitiveCount n = 12 * Nat.card (TernaryAgreementPointsOver n hn h3 K) := by
  have hc := card_ternarySupersingularGammaOne (ternaryLevel_ne_zero n h3 K) hn
  rw [← primitiveCount_eq_jordanTotient (n := n) (by omega)] at hc
  change (Nat.card (TernaryAgreementPointsOver n hn h3 K) : ℚ) = _ at hc
  have hc' : (primitiveCount n : ℚ) = (12 : ℚ) * Nat.card (TernaryAgreementPointsOver n hn h3 K) := by
    push_cast at hc
    linarith
  exact_mod_cast hc'

instance (K : Type) [Field K] [CharP K 3] [IsAlgClosed K] :
    Finite (TernaryAgreementPointsOver n hn h3 K) := by
  apply Nat.finite_of_card_ne_zero
  have h := primitiveCount_eq_twelve_mul_ternaryAgreementPointsOver n hn h3 K
  have hp := primitiveCount_pos (n := n) (by omega)
  omega

private theorem ternaryAgreementPointsOver_nonempty (K : Type) [Field K] [CharP K 3] [IsAlgClosed K] :
    Nonempty (TernaryAgreementPointsOver n hn h3 K) := by
  apply Finite.card_pos_iff.mp
  have h := primitiveCount_eq_twelve_mul_ternaryAgreementPointsOver n hn h3 K
  have hp := primitiveCount_pos (n := n) (by omega)
  omega

private theorem ternarySection_over (x : TernaryAgreementPoints n hn h3) :
    x.val ≫ structureMap n TernaryGeom = 𝟙 _ := by
  obtain ⟨α, hα⟩ := x.property
  rw [← hα]
  exact ((ModuliProblem.gammaOneRepresentableBy
    (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
      (ternaryLevel_ne_zero n h3 TernaryGeom)) hn).homEquiv.symm α).base_structureMap

private theorem frobenius_eq_diamond_at_ternarySection (x : TernaryAgreementPoints n hn h3) :
    x.val ≫ frobeniusPower n TernaryGeom 3 2 =
      x.val ≫ (diamondIso (baseField TernaryGeom)
        hn 3 (Nat.prime_three.coprime_iff_not_dvd.mpr h3)).hom := by
  classical
  obtain ⟨α, hα⟩ := x.property
  let W := ternarySupersingular TernaryGeom
  let e : (weierstrassEllObj W ⟶ levelFamily n (baseField TernaryGeom)) ≃
      (ModuliProblem.gammaOne (baseField TernaryGeom) n).obj
        (Opposite.op (weierstrassEllObj W)) :=
    (ModuliProblem.gammaOneRepresentableBy
      (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
        (ternaryLevel_ne_zero n h3 TernaryGeom)) hn).homEquiv
  let f := e.symm α
  let P := gammaOneEquivExactOrder W n
    (ternaryLevel_ne_zero n h3 TernaryGeom) α
  have hf : pullbackMarked (baseField TernaryGeom) f = geomPoint TernaryGeom W P.val := by
    have h := ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv
      (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr
        (ternaryLevel_ne_zero n h3 TernaryGeom)) hn f
    change (ModuliProblem.gammaOneEquiv (weierstrassEllObj W) (e f)).val = _ at h
    rw [show e f = α from e.apply_symm_apply α] at h
    exact (EllipticCurveGeom.pointsPullback_comp _ _ _ _ _).symm.trans
      (h.symm.trans (by
        change _ = W.toEllipticCurveGeomPointsMulEquiv.symm
          (W.toEllipticCurveGeomPointsMulEquiv _)
        exact (W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply _).symm))
  change x.val ≫ _ = x.val ≫ _
  rw [← hα]
  exact frobeniusSquared_eq_diamond_at_classifiedPoint n TernaryGeom 3
    hn (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
    (ternarySupersingular_isSupersingular TernaryGeom) P.val P.property f hf

end Points

section CanonicalFibre

variable (n : ℕ) [NeZero n] (hn : 4 ≤ n) (he : 2 ∣ n) (h3 : ¬ 3 ∣ n)

/-- The actual canonical nine-element fibre of the three-local modular model. -/
abbrev ternaryNineCurve :=
  pullback densityThreeNineBase
    (modularCanonicalThreeStructure n (ternaryLevel_ne_zero n h3 (ZMod 3)))

abbrev ternaryNineStructure : ternaryNineCurve n h3 ⟶ baseField TernaryNine :=
  pullback.fst _ _

private abbrev ternaryNineReduction : modularThreeDVR →+* TernaryNine :=
  (algebraMap (ZMod 3) TernaryNine).comp modularThreeResidueMap

/-- The fine open of the canonical nine-element fibre. -/
def ternaryNineOpen : geometricCurve n TernaryNine ⟶ ternaryNineCurve n h3 :=
  modularCanonicalThreeFiberOpen n (ternaryLevel_ne_zero n h3 (ZMod 3))
    ternaryNineReduction (ternaryLevel_ne_zero n h3 TernaryNine)

include hn in
theorem ternaryNineOpen_isOpenImmersion : IsOpenImmersion (ternaryNineOpen n h3) :=
  modularCanonicalThreeFiberOpen_isOpenImmersion n hn (ternaryLevel_ne_zero n h3 (ZMod 3))
    ternaryNineReduction (ternaryLevel_ne_zero n h3 TernaryNine)

@[reassoc (attr := simp)]
theorem ternaryNineOpen_comp :
    ternaryNineOpen n h3 ≫ ternaryNineStructure n h3 = structureMap n TernaryNine :=
  modularCanonicalThreeFiberOpen_comp n (ternaryLevel_ne_zero n h3 (ZMod 3))
    ternaryNineReduction (ternaryLevel_ne_zero n h3 TernaryNine)

include hn he in
theorem ternaryNineStructure_good :
    SmoothOfRelativeDimension 1 (ternaryNineStructure n h3) ∧
      IsProper (ternaryNineStructure n h3) ∧ GeometricallyIntegral (ternaryNineStructure n h3) := by
  let h3' := ternaryLevel_ne_zero n h3 (ZMod 3)
  obtain ⟨hs, hp⟩ := modularCanonicalThreeStructure_smooth_proper n hn he h3'
  have hi := modularCanonicalThreeStructure_geometricallyIntegral n hn he h3'
  have h := (IsPullback.of_hasPullback densityThreeNineBase (modularCanonicalThreeStructure n h3')).flip
  exact ⟨MorphismProperty.of_isPullback h hs, MorphismProperty.of_isPullback h hp,
    MorphismProperty.of_isPullback h hi⟩

private abbrev ternaryGeomCurve := pullback (ternaryNineStructure n h3) ternaryBaseChange

private abbrev ternaryGeomStructure :
    ternaryGeomCurve n h3 ⟶ baseField TernaryGeom := pullback.snd _ _

private def ternaryGeomOpen : geometricCurve n TernaryGeom ⟶ ternaryGeomCurve n h3 :=
  pullback.lift (baseChangeProjection n ternaryBaseChange ≫ ternaryNineOpen n h3)
    (structureMap n TernaryGeom) (by
      rw [Category.assoc, ternaryNineOpen_comp, baseChangeProjection_over])

include hn in
private theorem ternaryGeomOpen_isOpenImmersion :
    IsOpenImmersion (ternaryGeomOpen n h3) := by
  let c := ternaryNineStructure n h3
  let i := ternaryNineOpen n h3
  let φ := (isPullback_baseChangeProjection n ternaryBaseChange).isoPullback
  let a : Over.mk (structureMap n TernaryNine) ⟶ Over.mk c :=
    Over.homMk i (ternaryNineOpen_comp n h3)
  have := ternaryNineOpen_isOpenImmersion n hn h3
  have ha : IsOpenImmersion ((Over.pullback ternaryBaseChange).map a).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (Over.isPullback_pullback_map_left ternaryBaseChange a).flip
      (inferInstanceAs (IsOpenImmersion (ternaryNineOpen n h3)))
  have hFst :
      ((Over.pullback ternaryBaseChange).map a).left ≫ pullback.fst c ternaryBaseChange =
        pullback.fst (structureMap n TernaryNine) ternaryBaseChange ≫ i := by
    simp [a, c]
  have hSnd :
      ((Over.pullback ternaryBaseChange).map a).left ≫ pullback.snd c ternaryBaseChange =
        pullback.snd (structureMap n TernaryNine) ternaryBaseChange :=
    Over.w ((Over.pullback ternaryBaseChange).map a)
  have hEq : ternaryGeomOpen n h3 = φ.hom ≫ ((Over.pullback ternaryBaseChange).map a).left := by
    apply pullback.hom_ext
    · rw [ternaryGeomOpen, pullback.lift_fst, Category.assoc, hFst, ← Category.assoc]
      rw [(isPullback_baseChangeProjection n ternaryBaseChange).isoPullback_hom_fst]
    · rw [ternaryGeomOpen, pullback.lift_snd, Category.assoc, hSnd]
      exact (isPullback_baseChangeProjection n ternaryBaseChange).isoPullback_hom_snd.symm
  rw [hEq]
  infer_instance

private theorem ternaryGeomOpen_frobenius :
    frobeniusPower n TernaryGeom 3 2 ≫ ternaryGeomOpen n h3 =
      ternaryGeomOpen n h3 ≫
        baseChangedFrobenius ternaryBaseChange 2 ternaryNine_card (ternaryNineStructure n h3) := by
  apply pullback.hom_ext
  · simp only [ternaryGeomOpen, Category.assoc, pullback.lift_fst,
      baseChangedFrobenius_fst, pullback.lift_fst_assoc]
    rw [← Category.assoc, frobeniusPower_comp_baseChangeProjection,
      frobeniusPower_eq_qPowerFrobenius n 3 2 ternaryNine_card, Category.assoc,
      Scheme.qPowerFrobenius_naturality TernaryNine (structureMap n TernaryNine)
        (ternaryNineStructure n h3) (ternaryNineOpen n h3) 2 ternaryNine_card]
  · simp only [ternaryGeomOpen, Category.assoc, pullback.lift_snd,
      baseChangedFrobenius_snd, frobeniusPower_over]

include he in
/-- On the canonical nine-element fibre, Frobenius and the extending diamond agree at
the distinct geometric sections indexed by the supersingular level structures. -/
theorem ternaryNine_agreement :
    let c₀ := ternaryNineStructure n h3
    let C := pullback c₀ ternaryBaseChange
    let p := pullback.snd c₀ ternaryBaseChange
    ∃ D : C ≅ C, D.hom ≫ p = p ∧
      ∃ x : TernaryAgreementPoints n hn h3 → (baseField TernaryGeom ⟶ C),
        (∀ t, x t ≫ p = 𝟙 _) ∧
        Function.Injective (fun t ↦ x t (IsLocalRing.closedPoint TernaryGeom)) ∧
        ∀ t, x t ≫ baseChangedFrobenius ternaryBaseChange 2 ternaryNine_card c₀ =
          x t ≫ D.hom := by
  classical
  dsimp only
  let C := ternaryGeomCurve n h3
  let U := geometricCurve n TernaryGeom
  let c := ternaryGeomStructure n h3
  let i := ternaryGeomOpen n h3
  let δ := diamondIso (baseField TernaryGeom) hn 3 (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
  obtain ⟨hs, hp, hi⟩ := ternaryNineStructure_good n hn he h3
  have hc := IsPullback.of_hasPullback (ternaryNineStructure n h3) ternaryBaseChange
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral _ _ _ hc
  have : IsOpenImmersion i := ternaryGeomOpen_isOpenImmersion n hn h3
  obtain ⟨t₀⟩ := ternaryAgreementPointsOver_nonempty n hn h3 TernaryGeom
  have : Nonempty U := ⟨t₀.val (IsLocalRing.closedPoint TernaryGeom)⟩
  have : IsIntegral U := AlgebraicGeometry.isIntegral_of_isOpenImmersion i
  let _ : C.Over (baseField TernaryGeom) := ⟨c⟩
  let _ : U.Over (baseField TernaryGeom) := ⟨structureMap n TernaryGeom⟩
  have : IsProper (C ↘ baseField TernaryGeom) := MorphismProperty.of_isPullback hc hp
  have : SmoothOfRelativeDimension 1 (C ↘ baseField TernaryGeom) :=
    MorphismProperty.of_isPullback hc hs
  have : C.IsCurveOver TernaryGeom := Scheme.IsCurveOver.of_smooth TernaryGeom C
  have : Smooth (C ↘ baseField TernaryGeom) :=
    SmoothOfRelativeDimension.smooth 1 (C ↘ baseField TernaryGeom)
  have hiOver : i ≫ c = structureMap n TernaryGeom := by simp [i, c, ternaryGeomOpen]
  have : i.IsOver (baseField TernaryGeom) := ⟨hiOver⟩
  have : δ.hom.IsOver (baseField TernaryGeom) :=
    ⟨(diamondFamilyIso (baseField TernaryGeom) hn 3
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3)).hom.base_structureMap⟩
  obtain ⟨D, hD, hd⟩ := exists_extending_automorphism_of_isSmoothCurveOver (K := TernaryGeom) i δ
  refine ⟨D, hD.comp_over, (fun t ↦ t.val ≫ i), ?_, ?_, ?_⟩
  · intro t
    change (t.val ≫ i) ≫ c = 𝟙 _
    rw [Category.assoc, hiOver, ternarySection_over]
  · intro t u htu
    have h : t.val (IsLocalRing.closedPoint TernaryGeom) =
        u.val (IsLocalRing.closedPoint TernaryGeom) := i.isOpenEmbedding.injective htu
    let f := structureMap n TernaryGeom
    have ht : t.val ≫ f = 𝟙 _ := ternarySection_over n hn h3 t
    have hu : u.val ≫ f = 𝟙 _ := ternarySection_over n hn h3 u
    have : IsIso (f.residueFieldMap (t.val (IsLocalRing.closedPoint TernaryGeom))) :=
      isIso_residueFieldMap_of_section ht _
    exact Subtype.ext (hom_ext_of_isIso_residueFieldMap (f := f) (ht.trans hu.symm) h)
  · intro t
    change (t.val ≫ i) ≫ _ = (t.val ≫ i) ≫ D.hom
    have hf := ternaryGeomOpen_frobenius n h3
    change frobeniusPower n TernaryGeom 3 2 ≫ i = _ at hf
    rw [Category.assoc, ← hf, ← Category.assoc, frobenius_eq_diamond_at_ternarySection,
      Category.assoc, Category.assoc, hd]

end CanonicalFibre

section Weighted

attribute [local instance] MvPolynomial.gradedAlgebra

local instance : Algebra TernaryNine TernaryGeom :=
  ((IsAlgClosed.lift : TernaryNine →ₐ[ZMod 3] TernaryGeom).toRingHom).toAlgebra

local instance : IsScalarTower (ZMod 3) TernaryNine TernaryGeom :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    ((IsAlgClosed.lift : TernaryNine →ₐ[ZMod 3] TernaryGeom).commutes x).symm

local instance : IsGalois TernaryNine TernaryGeom := by
  have := Algebra.IsAlgebraic.tower_top (K := ZMod 3) TernaryNine (A := TernaryGeom)
  exact ⟨⟩

variable (n : ℕ) [NeZero n] (hn : 4 ≤ n) (he : 2 ∣ n) (h3 : ¬ 3 ∣ n)

local instance : (ternaryNineCurve n h3).Over (baseField TernaryNine) :=
  ⟨ternaryNineStructure n h3⟩

/-- The degree-`d` effective Cartier divisors of the canonical fibre. -/
abbrev ternaryNineDivisors (d : ℕ) :=
  letI : IsProper (ternaryNineStructure n h3) := (ternaryNineStructure_good n hn he h3).2.1
  letI : RelativeDimensionLE 1 (ternaryNineStructure n h3) :=
    letI : SmoothOfRelativeDimension 1 (ternaryNineStructure n h3) :=
      (ternaryNineStructure_good n hn he h3).1
    relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  relativeEffectiveCartierDegreeSubfunctor (ternaryNineStructure n h3) d

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A varying finite-flat family of degree `d` on the canonical special fibre
forces the inequality `J₂(n) ≤ 192d` of Theorem 1.3(a). -/
theorem ternary_density_threshold_of_varying_divisorFamily
    {σ : Type} [Fintype σ] [DecidableEq σ] (m d : ℕ) (A : AbelianVariety TernaryNine)
    [SmoothOfRelativeDimension (m + 1) A.toOver.hom]
    (D : (ternaryNineDivisors n hn he h3 d).toFunctor.obj
      (op (Over.mk A.toOver.hom)))
    (hVary : (Set.range (geometricCartierFibre A.toOver.hom D.val.val)).Infinite)
    (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ TernaryNine))
    [IsClosedImmersion j]
    (hj : j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ TernaryNine) = A.toOver.hom) :
    primitiveCount n ≤ 192 * d := by
  obtain ⟨τ, hτ, x, hx, hInj, hAgree⟩ := ternaryNine_agreement n hn he h3
  obtain ⟨t⟩ := ternaryAgreementPointsOver_nonempty n hn h3 TernaryGeom
  let : Fintype (TernaryAgreementPoints n hn h3) := Fintype.ofFinite _
  let S : Finset (TernaryAgreementPoints n hn h3) := Finset.univ
  have hDistinct : ∀ l ∈ S, ∀ u ∈ S, l ≠ u →
      x l (IsLocalRing.closedPoint TernaryGeom) ≠ x u (IsLocalRing.closedPoint TernaryGeom) :=
    fun _ _ _ _ h ↦ hInj.ne h
  have hs := ternaryNineStructure_good n hn he h3
  have : SmoothOfRelativeDimension 1 (ternaryNineStructure n h3) := hs.1
  have : GeometricallyIntegral (ternaryNineStructure n h3) := hs.2.2
  have : IsProper (ternaryNineStructure n h3) := hs.2.1
  have : SmoothOfRelativeDimension 1 (ternaryNineCurve n h3 ↘ Spec (.of TernaryNine)) := hs.1
  have : GeometricallyIntegral (ternaryNineCurve n h3 ↘ Spec (.of TernaryNine)) := hs.2.2
  have : IsProper (ternaryNineCurve n h3 ↘ Spec (.of TernaryNine)) := hs.2.1
  have : IsIntegral (ternaryNineCurve n h3) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (ternaryNineStructure n h3)
  have : (ternaryNineCurve n h3).IsCurveOver TernaryNine :=
    ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension (ternaryNineStructure n h3)⟩
  have hCart := (mem_relativeEffectiveCartierSubfunctor_obj_iff (ternaryNineStructure n h3)).mp
    D.val.property
  have hDom := curve_projection_surjective_of_varying_geometric_cartier_fibres
    A.toOver.hom D.val.val hCart d (fun y ↦ congrFun D.property y) hVary
  have hS : S.card ≤ 16 * d := by
    apply agreement_count_at_three_of_surjective_divisorFamily (C₀ := ternaryNineCurve n h3)
      (K := TernaryGeom) A S m d D hDom j hj 3 2 ternaryNine_card
      (by simpa using ternaryNine_card) (x t) (hx t) x hx hDistinct τ.hom hτ
    intro l _
    exact (hAgree l).symm
  have hCount : primitiveCount n = 12 * S.card := by
    change primitiveCount n = 12 * Fintype.card (TernaryAgreementPoints n hn h3)
    rw [← Nat.card_eq_fintype_card]
    exact primitiveCount_eq_twelve_mul_ternaryAgreementPointsOver n hn h3 TernaryGeom
  omega

/-- A varying finite-flat divisor family with a positive-dimensional projective abelian
parameter on the canonical nine-element fibre. -/
def HasVaryingModularTernaryDivisorFamily (d : ℕ) : Prop :=
  ∃ (A : AbelianVariety TernaryNine) (m : ℕ) (_ : SmoothOfRelativeDimension (m + 1) A.toOver.hom)
    (D : (ternaryNineDivisors n hn he h3 d).toFunctor.obj
      (op (Over.mk A.toOver.hom))),
    (Set.range (geometricCartierFibre A.toOver.hom D.val.val)).Infinite ∧
    ∃ (σ : Type) (_ : Finite σ)
      (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ TernaryNine)),
      IsClosedImmersion j ∧
      j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ TernaryNine) = A.toOver.hom

set_option backward.isDefEq.respectTransparency false in
/-- A positive-dimensional projective abelian variety mapping monomorphically to the
represented divisor functor supplies a varying family. -/
theorem hasVaryingModularTernaryDivisorFamily_of_mono_divisor
    (d : ℕ) (A : AbelianVariety TernaryNine) (hDim : 0 < A.dim)
    (hProj : letI : A.toScheme.Over (baseField TernaryNine) := ⟨A.toOver.hom⟩
      A.toScheme.IsProjectiveOver TernaryNine)
    {H : Over (baseField TernaryNine)}
    (r : (ternaryNineDivisors n hn he h3 d).toFunctor.RepresentableBy H)
    (w : Over.mk A.toOver.hom ⟶ H) [Mono w.left] :
    HasVaryingModularTernaryDivisorFamily n hn he h3 d := by
  let D := r.homEquiv w
  obtain ⟨m, hSmooth⟩ := exists_smoothOfRelativeDimension_succ_of_abelian_dim_pos A hDim
  have hdim : topologicalKrullDim A.toScheme = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension A.toOver.hom
  have : Nontrivial A.toScheme := not_subsingleton_iff_nontrivial.mp fun hSub ↦ by
    have hZero : topologicalKrullDim A.toScheme = 0 :=
      topologicalKrullDim_eq_zero_iff_subsingleton.mpr hSub
    rw [hdim] at hZero
    have hpos : (0 : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.succ_pos m
    exact hpos.ne' hZero
  have hMono : Mono w := Over.mono_of_mono_left w
  have hInj : Function.Injective
      (geometricCartierFibre (C := ternaryNineCurve n h3) A.toOver.hom D.val.val) := by
    intro y z hz
    have heq : (ternaryNineDivisors n hn he h3 d).toFunctor.map y.op D =
        (ternaryNineDivisors n hn he h3 d).toFunctor.map z.op D :=
      Subtype.ext (Subtype.ext hz)
    apply (cancel_mono w).mp
    apply r.homEquiv.injective
    rw [r.homEquiv_comp, r.homEquiv_comp]
    exact heq
  have := infinite_geometric_parameter_points A.toOver.hom
  let : A.toScheme.Over (baseField TernaryNine) := ⟨A.toOver.hom⟩
  have : A.toScheme.IsProjectiveOver TernaryNine := hProj
  obtain ⟨σ, hσ, j, hj⟩ := exists_polynomialProjectiveEmbedding (R := TernaryNine) (X := A.toScheme)
  exact ⟨A, m, hSmooth, D, Set.infinite_range_of_injective hInj, σ, hσ, j.left, hj, Over.w j⟩

theorem not_hasVaryingModularTernaryDivisorFamily_of_below_threshold (d : ℕ)
    (hd : 192 * d < primitiveCount n) : ¬ HasVaryingModularTernaryDivisorFamily n hn he h3 d := by
  classical
  rintro ⟨A, m, hA, D, hVary, σ, hσ, j, hj, hjOver⟩
  let : Fintype σ := Fintype.ofFinite σ
  exact hd.not_ge (ternary_density_threshold_of_varying_divisorFamily n hn he h3 m d A D hVary j hjOver)

end Weighted

#print axioms primitiveCount_eq_twelve_mul_ternaryAgreementPointsOver
#print axioms ternaryNine_agreement
#print axioms SectionFive.ternary_density_threshold_of_varying_divisorFamily
#print axioms hasVaryingModularTernaryDivisorFamily_of_mono_divisor
#print axioms not_hasVaryingModularTernaryDivisorFamily_of_below_threshold

end
end SectionFive
