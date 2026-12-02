import Theorem15
import SupersingularGonality
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Proper compactifications of the rational modular opens in Theorem 1.5

The rational `Y₁(N)` used in the arithmetic construction agrees with the based fine
moduli scheme. Its affine finite-type structure gives an actual scheme-theoretically
dense open immersion into a proper scheme over `ℚ`.

The normalization of this closure relative to the entire modular open gives a smooth
proper model with finite boundary at every level `37 · 2^(k+1)`. If the modular open
is integral, its smooth projective function-field model also has a canonical comparison
with any regular proper integral curve containing the prescribed open.

This file accompanies Filip Najman's Theorem 1.5 in
<https://hexagonmath.org/2611.01082v1>. Check with `lake env lean` in Tau Ceti at
`0f7badd622bda95ada899548faae284fd15f0cde` after building `Theorem15.lean`,
`SupersingularGonality.lean`, and their imports.
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SporadicIsogenyDescent

namespace RationalYOneCompactification

noncomputable section

universe u

open NajmanSupersingular.YOneModel (productIso)

private theorem productIso_inv_structureMap (N : ℕ) [NeZero N] (B : Scheme.{u}) :
    (productIso N B).inv ≫ (EllObj.yOne B N).structureMap = prod.fst := by
  have h : (productIso N B).hom ≫ prod.fst = (EllObj.yOne B N).structureMap :=
    prod.lift_fst _ _
  rw [← h, Iso.inv_hom_id_assoc]

abbrev rationalStructureMap (N : ℕ) : rationalYOne N ⟶ Spec (.of ℚ) := prod.fst

private theorem level_ne_zero (N : ℕ) [NeZero N] (x : Spec (.of ℚ)) :
    (N : (Spec (.of ℚ)).residueField x) ≠ 0 :=
  (AlgebraicGeometry.Spec.natCast_residueField_ne_zero_iff x).mpr (by exact_mod_cast NeZero.ne N)

theorem isAffine_rationalYOne (N : ℕ) [NeZero N] : IsAffine (rationalYOne N) := by
  have := EllObj.isAffine_yOne_base (Spec (.of ℚ)) N (level_ne_zero N)
  exact isAffine_of_isAffineHom (productIso N (Spec (.of ℚ))).inv

theorem smoothDimension_rationalYOne (N : ℕ) (hN : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (rationalStructureMap N) := by
  have : NeZero N := ⟨by omega⟩
  let e := productIso N (Spec (.of ℚ))
  have h : SmoothOfRelativeDimension 1 (EllObj.yOne (Spec (.of ℚ)) N).structureMap :=
    EllObj.smoothOfRelativeDimension_one_yOne_structureMap (Spec (.of ℚ)) N (level_ne_zero N) hN
  have hp : IsPullback e.inv (rationalStructureMap N)
      (EllObj.yOne (Spec (.of ℚ)) N).structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(productIso_inv_structureMap N _).trans (Category.comp_id _).symm⟩
  exact MorphismProperty.of_isPullback hp h

/-- A scheme-theoretically dense proper compactification of the actual rational modular open. -/
def properClosure (N : ℕ) (hN : 4 ≤ N) : DenseCompactification (rationalStructureMap N) := by
  have : NeZero N := ⟨by omega⟩
  have := isAffine_rationalYOne N
  have := smoothDimension_rationalYOne N hN
  have : Smooth (rationalStructureMap N) := SmoothOfRelativeDimension.smooth 1 _
  exact (nonempty_denseCompactification_of_isAffine (rationalStructureMap N)).some

/-- The actual rational modular open embeds in the chosen proper closure. -/
abbrev openToProperClosure (N : ℕ) (hN : 4 ≤ N) :
    rationalYOne N ⟶ (properClosure N hN).obj.Xbar := (properClosure N hN).obj.j

instance openToProperClosure_isOpenImmersion (N : ℕ) (hN : 4 ≤ N) :
    IsOpenImmersion (openToProperClosure N hN) := inferInstance

instance openToProperClosure_isDominant (N : ℕ) (hN : 4 ≤ N) :
    IsDominant (openToProperClosure N hN) := inferInstance

theorem openToProperClosure_comp (N : ℕ) (hN : 4 ≤ N) :
    openToProperClosure N hN ≫ (properClosure N hN).obj.p = rationalStructureMap N :=
  (properClosure N hN).obj.obj.ι_π

attribute [local instance] specializationOrder in
private theorem finite_of_dimension_lt_one {T : Type u} [TopologicalSpace T] [T0Space T]
    [QuasiSober T] [TopologicalSpace.NoetherianSpace T] (h : topologicalKrullDim T < 1) :
    Finite T := by
  have hzero : topologicalKrullDim T ≤ 0 := by
    cases hD : topologicalKrullDim T using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
        have ha : a < (1 : ℕ∞) := WithBot.coe_lt_coe.mp (hD ▸ h)
        exact WithBot.coe_le_coe.mpr (Order.lt_one_iff.mp ha).le
  have hmax := Order.krullDim_nonpos_iff_forall_isMax.mp hzero
  let e := irreducibleSetEquivPoints (α := T)
  let f : T → irreducibleComponents T := fun x ↦ ⟨e.symm x, by
    rw [irreducibleComponents_eq_maximals_closed]
    refine ⟨⟨(e.symm x).isClosed', (e.symm x).isIrreducible'⟩, ?_⟩
    intro B hB hsub
    exact hmax _ (show e.symm x ≤ (⟨B, hB.2, hB.1⟩ : TopologicalSpace.IrreducibleCloseds T)
      from hsub)⟩
  have : Finite (irreducibleComponents T) := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  exact Finite.of_injective f fun x y hxy ↦ e.symm.injective
    (TopologicalSpace.IrreducibleCloseds.ext (congrArg Subtype.val hxy))

/-- The proper closure of a nonempty rational modular open has finite boundary, without an
irreducibility assumption on the open. -/
theorem properClosure_finite_boundary (N : ℕ) (hN : 4 ≤ N) [Nonempty (rationalYOne N)] :
    (Set.range (openToProperClosure N hN))ᶜ.Finite := by
  let C := properClosure N hN
  let i := openToProperClosure N hN
  have : CompactSpace C.obj.Xbar := QuasiCompact.compactSpace_of_compactSpace C.obj.p
  have : IsNoetherian C.obj.Xbar := { __ := LocallyOfFiniteType.isLocallyNoetherian C.obj.p }
  have := smoothDimension_rationalYOne N hN
  have hdim : topologicalKrullDim (rationalYOne N) = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (rationalStructureMap N)
  have hr : topologicalKrullDim (Set.range i) = 1 :=
    (i.isoOpensRange.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans hdim
  have hboundary := topologicalKrullDim_closure_sdiff_lt_of_isLocallyClosed C.obj.p
    i.isOpenEmbedding.isOpen_range.isLocallyClosed (Set.range_nonempty i)
  rw [i.denseRange.closure_eq, ← Set.compl_eq_univ_sdiff, hr] at hboundary
  have hc := i.isOpenEmbedding.isOpen_range.isClosed_compl
  have : QuasiSober ((Set.range i)ᶜ : Set C.obj.Xbar) := hc.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite ((Set.range i)ᶜ : Set C.obj.Xbar) := finite_of_dimension_lt_one hboundary
  exact Set.toFinite _

section RelativeNormalization

variable (N : ℕ) (hN : 4 ≤ N)

private theorem rationalYOne_isRegular (hN : 4 ≤ N) : IsRegular (rationalYOne N) := by
  have := smoothDimension_rationalYOne N hN
  have : Smooth (rationalStructureMap N) := SmoothOfRelativeDimension.smooth 1 _
  have := LocallyOfFiniteType.isLocallyNoetherian (rationalStructureMap N)
  exact ⟨isRegularLocalRing_stalk_of_smooth (rationalStructureMap N)⟩

instance openToProperClosure_isAffineHom : IsAffineHom (openToProperClosure N hN) := by
  have : NeZero N := ⟨by omega⟩
  have := isAffine_rationalYOne N
  have : IsAffineHom (openToProperClosure N hN ≫ (properClosure N hN).obj.p) := by
    rw [openToProperClosure_comp]
    infer_instance
  exact IsAffineHom.of_comp (openToProperClosure N hN) (properClosure N hN).obj.p

/-- The normalization of the proper closure relative to the whole smooth modular open. -/
abbrev relativeNormalizedCurve : Scheme := (openToProperClosure N hN).normalization

abbrev relativeNormalizationMap : relativeNormalizedCurve N hN ⟶ (properClosure N hN).obj.Xbar :=
  (openToProperClosure N hN).fromNormalization

instance relativeNormalizationMap_isFinite : IsFinite (relativeNormalizationMap N hN) := by
  let g := (properClosure N hN).obj.p
  let j := openToProperClosure N hN
  have : IsRegular (rationalYOne N) := rationalYOne_isRegular N hN
  refine j.isFinite_fromNormalization_iff.mpr fun V hV ↦ ?_
  let := (j.app V).hom.toAlgebra
  let : Algebra ℚ Γ((properClosure N hN).obj.Xbar, V) :=
    ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ g.appLE ⊤ V le_top).hom.toAlgebra
  have : Algebra.FiniteType ℚ Γ((properClosure N hN).obj.Xbar, V) :=
    g.finiteType_ΓSpecIso_inv_comp_appLE hV
  have : TauCeti.Ring.IsNagata Γ((properClosure N hN).obj.Xbar, V) :=
    TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType ℚ _
  have : Algebra.FiniteType Γ((properClosure N hN).obj.Xbar, V) Γ(rationalYOne N, j ⁻¹ᵁ V) := by
    apply RingHom.finiteType_algebraMap.mp
    change (j.app V).hom.FiniteType
    rw [j.app_eq_appLE]
    exact j.finiteType_appLE hV (hV.preimage j) le_rfl
  exact TauCeti.Ring.IsNagata.finite_integralClosure _

abbrev relativeNormalizedStructure : relativeNormalizedCurve N hN ⟶ Spec (.of ℚ) :=
  relativeNormalizationMap N hN ≫ (properClosure N hN).obj.p

instance relativeNormalizedStructure_isProper : IsProper (relativeNormalizedStructure N hN) :=
  inferInstance

/-- The original fine moduli scheme is still a dense open in the relative normalization. -/
abbrev openToRelativeNormalizedCurve : rationalYOne N ⟶ relativeNormalizedCurve N hN :=
  (openToProperClosure N hN).toNormalization

instance openToRelativeNormalizedCurve_isOpenImmersion :
    IsOpenImmersion (openToRelativeNormalizedCurve N hN) :=
  MorphismProperty.of_isPullback (openToProperClosure N hN).isPullback_toNormalization.flip
    (show IsOpenImmersion (openToProperClosure N hN) from inferInstance)

instance openToRelativeNormalizedCurve_isDominant :
    IsDominant (openToRelativeNormalizedCurve N hN) := inferInstance

theorem openToRelativeNormalizedCurve_comp :
    openToRelativeNormalizedCurve N hN ≫ relativeNormalizedStructure N hN = rationalStructureMap N := by
  rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, openToProperClosure_comp]

theorem relativeNormalizedCurve_finite_boundary [Nonempty (rationalYOne N)] :
    (Set.range (openToRelativeNormalizedCurve N hN))ᶜ.Finite := by
  let j := openToProperClosure N hN
  have e : relativeNormalizationMap N hN ⁻¹ᵁ j.opensRange =
      (openToRelativeNormalizedCurve N hN).opensRange :=
    Scheme.preimage_opensRange_of_isPullback j.isPullback_toNormalization.flip
  have he : (relativeNormalizationMap N hN) ⁻¹' Set.range j =
      Set.range (openToRelativeNormalizedCurve N hN) :=
    congrArg (fun V : (relativeNormalizedCurve N hN).Opens ↦
      (V : Set ↥(relativeNormalizedCurve N hN))) e
  rw [← he, ← Set.preimage_compl]
  exact (relativeNormalizationMap N hN).finite_preimage (properClosure_finite_boundary N hN)

theorem relativeNormalizedCurve_dim [Nonempty (rationalYOne N)] :
    topologicalKrullDim (relativeNormalizedCurve N hN) = 1 := by
  let C := properClosure N hN
  let j := openToProperClosure N hN
  let i := openToRelativeNormalizedCurve N hN
  have : CompactSpace C.obj.Xbar := QuasiCompact.compactSpace_of_compactSpace C.obj.p
  have := smoothDimension_rationalYOne N hN
  have hU : topologicalKrullDim (rationalYOne N) = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (rationalStructureMap N)
  have hr : topologicalKrullDim (Set.range j) = 1 :=
    (j.isoOpensRange.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans hU
  have hC := topologicalKrullDim_closure_of_isLocallyClosed C.obj.p
    j.isOpenEmbedding.isOpen_range.isLocallyClosed
  rw [j.denseRange.closure_eq, hr,
    (Homeomorph.Set.univ C.obj.Xbar).isHomeomorph.topologicalKrullDim_eq _] at hC
  refine le_antisymm ((relativeNormalizationMap N hN).topologicalKrullDim_le.trans hC.le) ?_
  exact hU ▸ i.isOpenEmbedding.isInducing.topologicalKrullDim_le

instance relativeNormalizedCurve_smooth [Nonempty (rationalYOne N)] :
    Smooth (relativeNormalizedStructure N hN) := by
  have := smoothDimension_rationalYOne N hN
  have : Smooth (rationalStructureMap N) := SmoothOfRelativeDimension.smooth 1 _
  have := LocallyOfFiniteType.isLocallyNoetherian (rationalStructureMap N)
  have : IsRegular (rationalYOne N) := rationalYOne_isRegular N hN
  have : IsNormalScheme (relativeNormalizedCurve N hN) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (relativeNormalizedStructure N hN)
  have : IsRegular (relativeNormalizedCurve N hN) :=
    .of_isNormalScheme_of_topologicalKrullDim_le_one (relativeNormalizedCurve_dim N hN).le
  exact (relativeNormalizedStructure N hN).smooth_of_isRegularLocalRing_stalk

end RelativeNormalization

section Normalized

variable (N : ℕ) (hN : 4 ≤ N) [IsIntegral (rationalYOne N)]

private abbrev closureScheme := (properClosure N hN).obj.Xbar

private instance closureScheme_isIntegral : IsIntegral (closureScheme N hN) := by
  let j := openToProperClosure N hN
  have hirred : IsIrreducible (closure (Set.range j)) := by
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ (rationalYOne N)).image j j.continuous.continuousOn).closure
  rw [j.denseRange.closure_eq] at hirred
  have : IrreducibleSpace (closureScheme N hN) := (irreducibleSpace_def _).mpr hirred
  have : IsReduced (closureScheme N hN) := IsSchemeTheoreticallyDominant.isReduced j
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private instance closureScheme_over : (closureScheme N hN).Over (Spec (.of ℚ)) :=
  ⟨(properClosure N hN).obj.p⟩

private instance closureScheme_isCurveOver : (closureScheme N hN).IsCurveOver ℚ := by
  let C := (properClosure N hN).obj
  refine Scheme.isCurveOver_iff.mpr ⟨inferInstance, ?_, ?_⟩
  · change IsProper C.p
    infer_instance
  · rw [← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType C.p C.j.isOpenEmbedding]
    have := smoothDimension_rationalYOne N hN
    exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (rationalStructureMap N)

private abbrev closureGeneric := (closureScheme N hN).fromSpecStalk (genericPoint (closureScheme N hN))

/-- When the rational open is integral, normalization of its closure gives its smooth projective
function-field model. The construction uses the actual fine moduli open. -/
def normalizedCurve : Scheme := (closureGeneric N hN).normalization

private abbrev normalizationMap : normalizedCurve N hN ⟶ closureScheme N hN :=
  (closureGeneric N hN).fromNormalization

instance normalizedCurve_isIntegral : IsIntegral (normalizedCurve N hN) := by
  unfold normalizedCurve
  infer_instance

instance normalizedCurve_over : (normalizedCurve N hN).Over (Spec (.of ℚ)) :=
  ⟨normalizationMap N hN ≫ (properClosure N hN).obj.p⟩

private instance normalizationMap_isOver : (normalizationMap N hN).IsOver (Spec (.of ℚ)) := ⟨rfl⟩

instance normalizedCurve_isCurveOver : (normalizedCurve N hN).IsCurveOver ℚ := by
  let : ((closureGeneric N hN).normalization).Over (Spec (.of ℚ)) := normalizedCurve_over N hN
  let : ((closureGeneric N hN).fromNormalization).IsOver (Spec (.of ℚ)) := normalizationMap_isOver N hN
  exact Scheme.IsCurveOver.isCurveOver_normalization ℚ (X := closureScheme N hN)

instance normalizedCurve_isRegular : IsRegular (normalizedCurve N hN) :=
  Scheme.IsCurveOver.isRegular_normalization ℚ

instance normalizedCurve_isProjective : (normalizedCurve N hN).IsProjectiveOver ℚ := inferInstance

instance normalizedCurve_smooth : Smooth (normalizedCurve N hN ↘ Spec (.of ℚ)) :=
  (normalizedCurve N hN ↘ Spec (.of ℚ)).smooth_of_isRegularLocalRing_stalk

private abbrev closureChart : (closureScheme N hN).Opens := (openToProperClosure N hN).opensRange

private instance normalizationMap_restrict_isIso : IsIso (normalizationMap N hN ∣_ closureChart N hN) := by
  let j := openToProperClosure N hN
  have : NeZero N := ⟨by omega⟩
  have := isAffine_rationalYOne N
  have hU : IsAffineOpen (closureChart N hN) := isAffineOpen_opensRange j
  have hV : j ⁻¹ᵁ closureChart N hN = ⊤ := by simp [closureChart, j]
  have : IsNormalScheme (rationalYOne N) := by
    have := smoothDimension_rationalYOne N hN
    have : Smooth (rationalStructureMap N) := SmoothOfRelativeDimension.smooth 1 _
    have := LocallyOfFiniteType.isLocallyNoetherian (rationalStructureMap N)
    have : IsRegular (rationalYOne N) := ⟨isRegularLocalRing_stalk_of_smooth (rationalStructureMap N)⟩
    infer_instance
  have hcl : IsIntegrallyClosed Γ(rationalYOne N, j ⁻¹ᵁ closureChart N hN) := by
    rw [hV]
    exact IsNormalScheme.isIntegrallyClosed_of_isAffineOpen (isAffineOpen_top _)
  have : IsIso (j.app (closureChart N hN)) := j.isIso_app _ le_rfl
  have : IsIntegrallyClosed Γ(closureScheme N hN, closureChart N hN) :=
    IsIntegrallyClosed.of_equiv (asIso (j.app (closureChart N hN))).commRingCatIsoToRingEquiv.symm
  exact isIso_morphismRestrict_fromNormalization_of_isIntegrallyClosed hU

/-- The original fine moduli scheme is a dense open of the normalized curve. -/
def openToNormalizedCurve : rationalYOne N ⟶ normalizedCurve N hN :=
  (openToProperClosure N hN).isoOpensRange.hom ≫
    inv (normalizationMap N hN ∣_ closureChart N hN) ≫
    ((normalizationMap N hN) ⁻¹ᵁ closureChart N hN).ι

instance openToNormalizedCurve_isOpenImmersion : IsOpenImmersion (openToNormalizedCurve N hN) := by
  unfold openToNormalizedCurve
  infer_instance

instance openToNormalizedCurve_isDominant : IsDominant (openToNormalizedCurve N hN) :=
  (openToNormalizedCurve N hN).isDominant_of_isOpenMap
    (openToNormalizedCurve N hN).isOpenEmbedding.isOpenMap

private theorem openToNormalizedCurve_normalizationMap :
    openToNormalizedCurve N hN ≫ normalizationMap N hN = openToProperClosure N hN := by
  simp only [openToNormalizedCurve, Category.assoc, ← morphismRestrict_ι,
    IsIso.inv_hom_id_assoc, Scheme.Hom.isoOpensRange_hom_ι]

theorem openToNormalizedCurve_comp :
    openToNormalizedCurve N hN ≫ (normalizedCurve N hN ↘ Spec (.of ℚ)) = rationalStructureMap N := by
  change openToNormalizedCurve N hN ≫ normalizationMap N hN ≫ (properClosure N hN).obj.p = _
  rw [← Category.assoc, openToNormalizedCurve_normalizationMap, openToProperClosure_comp]

theorem normalizedCurve_finite_boundary : (Set.range (openToNormalizedCurve N hN))ᶜ.Finite := by
  have : CompactSpace (normalizedCurve N hN) :=
    QuasiCompact.compactSpace_of_compactSpace (normalizedCurve N hN ↘ Spec (.of ℚ))
  have : IsNoetherian (normalizedCurve N hN) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (normalizedCurve N hN ↘ Spec (.of ℚ)) }
  let i := openToNormalizedCurve N hN
  have hd : Dense (Set.range i) := i.denseRange
  obtain ⟨y, hy⟩ := hd.nonempty
  have hgen := (genericPoint_specializes y).mem_open i.isOpenEmbedding.isOpen_range hy
  exact TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ).le
    i.isOpenEmbedding.isOpen_range.isClosed_compl (not_not_intro hgen)

private instance rationalYOne_over : (rationalYOne N).Over (Spec (.of ℚ)) := ⟨rationalStructureMap N⟩

private def openFunctionFieldEquiv {X : Scheme.{0}} [X.Over (Spec (.of ℚ))] [IsIntegral X]
    (j : rationalYOne N ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalStructureMap N) :
    X.functionField ≃ₐ[ℚ] (rationalYOne N).functionField := by
  have : j.IsOver (Spec (.of ℚ)) := ⟨hj⟩
  have : IsDominant j := j.isDominant_of_isOpenMap j.isOpenEmbedding.isOpenMap
  exact AlgEquiv.ofRingEquiv (f := j.functionFieldEquiv) (j.functionFieldMap_algebraMap ℚ)

/-- The normalized curve is isomorphic to any regular proper integral curve containing the
same fine modular open. The isomorphism is induced by the common function field. -/
def normalizedCurveIsoOfOpen {X : Scheme.{0}} [X.Over (Spec (.of ℚ))]
    [X.IsCurveOver ℚ] [IsRegular X] (j : rationalYOne N ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalStructureMap N) : normalizedCurve N hN ≅ X :=
  Scheme.isoOfFunctionFieldAlgEquiv
    (Scheme.IsCurveOver.valuationRing_stalk ℚ (normalizedCurve N hN))
    (Scheme.IsCurveOver.valuationRing_stalk ℚ X)
    ((openFunctionFieldEquiv N j hj).trans
      (openFunctionFieldEquiv N (openToNormalizedCurve N hN) (openToNormalizedCurve_comp N hN)).symm)

/-- The comparison of normalized models restricts to the prescribed inclusion of the fine
modular open. -/
theorem openToNormalizedCurve_comp_isoOfOpen {X : Scheme.{0}} [X.Over (Spec (.of ℚ))]
    [X.IsCurveOver ℚ] [IsRegular X] (j : rationalYOne N ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalStructureMap N) :
    openToNormalizedCurve N hN ≫ (normalizedCurveIsoOfOpen N hN j hj).hom = j := by
  let i := openToNormalizedCurve N hN
  let m := normalizedCurveIsoOfOpen N hN j hj
  let a := openFunctionFieldEquiv N i (openToNormalizedCurve_comp N hN)
  let b := openFunctionFieldEquiv N j hj
  have : i.IsOver (Spec (.of ℚ)) := ⟨openToNormalizedCurve_comp N hN⟩
  have : j.IsOver (Spec (.of ℚ)) := ⟨hj⟩
  have : m.hom.IsOver (Spec (.of ℚ)) := by
    dsimp [m, normalizedCurveIsoOfOpen]
    infer_instance
  have : IsDominant j := j.isDominant_of_isOpenMap j.isOpenEmbedding.isOpenMap
  have hm : m.hom.functionFieldMap = CommRingCat.ofHom (b.trans a.symm).toAlgHom.toRingHom :=
    Scheme.functionFieldMap_homOfFunctionFieldAlgHom _ _
  change i ≫ m.hom = j
  apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of ℚ))
  rw [Scheme.Hom.functionFieldMap_comp, hm]
  exact CommRingCat.hom_ext (RingHom.ext fun z ↦ a.apply_symm_apply (b z))

end Normalized

section Theorem15

open GonalityIsogenyClass

/-- Level `37 · 2^(k+1)`, which runs through all positive exponents. -/
abbrev level (k : ℕ) := 37 * 2 ^ (k + 1)

theorem four_le_level (k : ℕ) : 4 ≤ level k := by
  have h : 0 < 2 ^ (k + 1) := by positivity
  unfold level
  omega

private theorem levelOpen_nonempty (k : ℕ) : Nonempty (rationalYOne (level k)) := by
  obtain ⟨y, -, -⟩ := theorem15_closed_points k
  exact ⟨y⟩

abbrev relativeLevelCurve (k : ℕ) : Scheme.{0} := relativeNormalizedCurve (level k) (four_le_level k)

abbrev relativeLevelStructure (k : ℕ) : relativeLevelCurve k ⟶ Spec (.of ℚ) :=
  relativeNormalizedStructure (level k) (four_le_level k)

instance relativeLevelStructure_smooth (k : ℕ) : Smooth (relativeLevelStructure k) := by
  have := levelOpen_nonempty k
  exact relativeNormalizedCurve_smooth (level k) (four_le_level k)

abbrev relativeLevelOpen (k : ℕ) : rationalYOne (level k) ⟶ relativeLevelCurve k :=
  openToRelativeNormalizedCurve (level k) (four_le_level k)

theorem relativeLevel_finite_boundary (k : ℕ) : (Set.range (relativeLevelOpen k))ᶜ.Finite := by
  have := levelOpen_nonempty k
  exact relativeNormalizedCurve_finite_boundary (level k) (four_le_level k)

theorem relativeLevel_dim (k : ℕ) : topologicalKrullDim (relativeLevelCurve k) = 1 := by
  have := levelOpen_nonempty k
  exact relativeNormalizedCurve_dim (level k) (four_le_level k)

abbrev levelClosure (k : ℕ) : Scheme.{0} := (properClosure (level k) (four_le_level k)).obj.Xbar

abbrev levelClosureStructure (k : ℕ) : levelClosure k ⟶ Spec (.of ℚ) :=
  (properClosure (level k) (four_le_level k)).obj.p

instance levelClosureStructure_isProper (k : ℕ) : IsProper (levelClosureStructure k) := inferInstance

abbrev levelOpenImmersion (k : ℕ) : rationalYOne (level k) ⟶ levelClosure k :=
  openToProperClosure (level k) (four_le_level k)

theorem levelClosure_finite_boundary (k : ℕ) : (Set.range (levelOpenImmersion k))ᶜ.Finite := by
  have := levelOpen_nonempty k
  exact properClosure_finite_boundary (level k) (four_le_level k)

theorem levelClosure_densityBound_iff (k a c : ℕ) :
    SporadicLifts.DensityBound (rationalStructureMap (level k)) a c ↔
      SporadicLifts.DensityBound (levelClosureStructure k) a c := by
  have := LocallyOfFiniteType.jacobsonSpace (levelClosureStructure k)
  have hc := SporadicCompactification.densityBound_openImmersion_iff (levelClosureStructure k)
    (levelOpenImmersion k) (levelClosure_finite_boundary k) a c
  rwa [openToProperClosure_comp] at hc

/-- The density estimate gives sporadic points on the actual proper closures constructed from
the fine `Y₁` moduli schemes, with their degrees and geometric `j`-invariants. -/
theorem theorem15_sporadic_on_properClosures
    (hDensity : ∀ k, SporadicLifts.DensityBound (levelClosureStructure k) (684 * (3 * 4 ^ k)) 96) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ k, a k ≠ -9317) ∧
      (∀ k, IsIn1225b2IsogenyClass (a k)) ∧ ∀ k,
        ∃ (x : levelClosure k) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level k)),
          SporadicLifts.IsSporadic (levelClosureStructure k) x ∧
          (levelClosureStructure k).residueDegree x ≤ 6 * 3 * 4 ^ k ∧
          (f ≫ levelOpenImmersion k) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a k := by
  obtain ⟨a, ha, hstart, hisog, hp⟩ := theorem15_sporadic_on_compactifications
    levelClosure levelClosureStructure levelOpenImmersion
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun k ↦ openToProperClosure_comp (level k) (four_le_level k)) hDensity
  exact ⟨a, ha, hstart, hisog, fun k ↦ by
    obtain ⟨y, f, hs, hd, hf, hj⟩ := hp k
    exact ⟨levelOpenImmersion k y, f, hs, hd,
      congrArg (fun z : rationalYOne (level k) ↦ levelOpenImmersion k z) hf, hj⟩⟩

end Theorem15

#print axioms productIso
#print axioms smoothDimension_rationalYOne
#print axioms properClosure
#print axioms openToProperClosure_comp
#print axioms properClosure_finite_boundary
#print axioms relativeNormalizationMap_isFinite
#print axioms relativeNormalizedStructure_isProper
#print axioms openToRelativeNormalizedCurve_isOpenImmersion
#print axioms openToRelativeNormalizedCurve_isDominant
#print axioms openToRelativeNormalizedCurve_comp
#print axioms relativeLevel_finite_boundary
#print axioms relativeLevel_dim
#print axioms relativeLevelStructure_smooth
#print axioms normalizedCurve_smooth
#print axioms normalizedCurve_isProjective
#print axioms normalizedCurve_finite_boundary
#print axioms openToNormalizedCurve_comp_isoOfOpen
#print axioms levelClosure_finite_boundary
#print axioms theorem15_sporadic_on_properClosures

end
end RationalYOneCompactification
