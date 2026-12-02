import Theorem13bRationalCompactAffine
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # A proper compactification of the rational coarse modular open -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u

variable (N : ℕ) [NeZero N] (G : Subgroup (GL (Fin 2) (ZMod N))) (hl : 4 ≤ N)

private def properClosure : DenseCompactification (rationalCoarseStructure N G hl) := by
  have := (rationalCoarseOpen_affine_finiteType N G hl).1
  have := (rationalCoarseOpen_affine_finiteType N G hl).2
  exact (nonempty_denseCompactification_of_isAffine (rationalCoarseStructure N G hl)).some

private abbrev openToProperClosure :
    rationalCoarseOpen N G hl ⟶ (properClosure N G hl).obj.Xbar :=
  (properClosure N G hl).obj.j

private theorem openToProperClosure_comp :
    openToProperClosure N G hl ≫ (properClosure N G hl).obj.p = rationalCoarseStructure N G hl :=
  (properClosure N G hl).obj.obj.ι_π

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
private theorem properClosure_finite_boundary :
    (Set.range (openToProperClosure N G hl))ᶜ.Finite := by
  let C := properClosure N G hl
  let i := openToProperClosure N G hl
  have : CompactSpace C.obj.Xbar := QuasiCompact.compactSpace_of_compactSpace C.obj.p
  have : IsNoetherian C.obj.Xbar := { __ := LocallyOfFiniteType.isLocallyNoetherian C.obj.p }
  have hdim : topologicalKrullDim (rationalCoarseOpen N G hl) = 1 :=
    rationalCoarseOpen_dimension N G hl
  have hr : topologicalKrullDim (Set.range i) = 1 :=
    (i.isoOpensRange.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans hdim
  have := rationalCoarseOpen_nonempty N G hl
  have hboundary := topologicalKrullDim_closure_sdiff_lt_of_isLocallyClosed C.obj.p
    i.isOpenEmbedding.isOpen_range.isLocallyClosed (Set.range_nonempty i)
  rw [i.denseRange.closure_eq, ← Set.compl_eq_univ_sdiff, hr] at hboundary
  have hc := i.isOpenEmbedding.isOpen_range.isClosed_compl
  have : QuasiSober ((Set.range i)ᶜ : Set C.obj.Xbar) := hc.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite ((Set.range i)ᶜ : Set C.obj.Xbar) := finite_of_dimension_lt_one hboundary
  exact Set.toFinite _

instance openToProperClosure_isAffineHom : IsAffineHom (openToProperClosure N G hl) := by
  have := (rationalCoarseOpen_affine_finiteType N G hl).1
  have : IsAffineHom (openToProperClosure N G hl ≫ (properClosure N G hl).obj.p) := by
    rw [openToProperClosure_comp]
    infer_instance
  exact IsAffineHom.of_comp (openToProperClosure N G hl) (properClosure N G hl).obj.p

/-- The normalization of the proper closure relative to the rational coarse modular open. -/
abbrev rationalXG : Scheme := (openToProperClosure N G hl).normalization

private abbrev relativeNormalizationMap : rationalXG N G hl ⟶ (properClosure N G hl).obj.Xbar :=
  (openToProperClosure N G hl).fromNormalization

instance relativeNormalizationMap_isFinite : IsFinite (relativeNormalizationMap N G hl) := by
  let g := (properClosure N G hl).obj.p
  let j := openToProperClosure N G hl
  have := rationalCoarseOpen_reduced N G hl
  refine j.isFinite_fromNormalization_iff.mpr fun V hV ↦ ?_
  let := (j.app V).hom.toAlgebra
  let : Algebra ℚ Γ((properClosure N G hl).obj.Xbar, V) :=
    ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ g.appLE ⊤ V le_top).hom.toAlgebra
  have : Algebra.FiniteType ℚ Γ((properClosure N G hl).obj.Xbar, V) :=
    g.finiteType_ΓSpecIso_inv_comp_appLE hV
  have : TauCeti.Ring.IsNagata Γ((properClosure N G hl).obj.Xbar, V) :=
    TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType ℚ _
  have : Algebra.FiniteType Γ((properClosure N G hl).obj.Xbar, V) Γ(rationalCoarseOpen N G hl, j ⁻¹ᵁ V) := by
    apply RingHom.finiteType_algebraMap.mp
    change (j.app V).hom.FiniteType
    rw [j.app_eq_appLE]
    exact j.finiteType_appLE hV (hV.preimage j) le_rfl
  exact TauCeti.Ring.IsNagata.finite_integralClosure _

abbrev rationalXGStructure : rationalXG N G hl ⟶ Spec (.of ℚ) :=
  relativeNormalizationMap N G hl ≫ (properClosure N G hl).obj.p

instance rationalXG_isProper : IsProper (rationalXGStructure N G hl) :=
  inferInstance

/-- The rational coarse moduli scheme is still a dense open in the relative normalization. -/
abbrev rationalXGOpen : rationalCoarseOpen N G hl ⟶ rationalXG N G hl :=
  (openToProperClosure N G hl).toNormalization

instance rationalXGOpen_isOpenImmersion :
    IsOpenImmersion (rationalXGOpen N G hl) :=
  MorphismProperty.of_isPullback (openToProperClosure N G hl).isPullback_toNormalization.flip
    (show IsOpenImmersion (openToProperClosure N G hl) from inferInstance)

instance rationalXGOpen_isDominant :
    IsDominant (rationalXGOpen N G hl) := by
  have := (rationalCoarseOpen_affine_finiteType N G hl).1
  have := (rationalCoarseOpen_affine_finiteType N G hl).2
  have : IsNoetherian (rationalCoarseOpen N G hl) := isNoetherian_of_finiteType (rationalCoarseStructure N G hl)
  infer_instance

theorem rationalXGOpen_over :
    rationalXGOpen N G hl ≫ rationalXGStructure N G hl = rationalCoarseStructure N G hl := by
  rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, openToProperClosure_comp]

theorem rationalXGOpen_finite_boundary :
    (Set.range (rationalXGOpen N G hl))ᶜ.Finite := by
  let j := openToProperClosure N G hl
  have e : relativeNormalizationMap N G hl ⁻¹ᵁ j.opensRange =
      (rationalXGOpen N G hl).opensRange :=
    Scheme.preimage_opensRange_of_isPullback j.isPullback_toNormalization.flip
  have he : (relativeNormalizationMap N G hl) ⁻¹' Set.range j =
      Set.range (rationalXGOpen N G hl) :=
    congrArg (fun V : (rationalXG N G hl).Opens ↦
      (V : Set ↥(rationalXG N G hl))) e
  rw [← he, ← Set.preimage_compl]
  exact (relativeNormalizationMap N G hl).finite_preimage (properClosure_finite_boundary N G hl)

theorem rationalXG_dimension :
    topologicalKrullDim (rationalXG N G hl) = 1 := by
  let C := properClosure N G hl
  let j := openToProperClosure N G hl
  let i := rationalXGOpen N G hl
  have : CompactSpace C.obj.Xbar := QuasiCompact.compactSpace_of_compactSpace C.obj.p
  have hU : topologicalKrullDim (rationalCoarseOpen N G hl) = 1 :=
    rationalCoarseOpen_dimension N G hl
  have hr : topologicalKrullDim (Set.range j) = 1 :=
    (j.isoOpensRange.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans hU
  have hC := topologicalKrullDim_closure_of_isLocallyClosed C.obj.p
    j.isOpenEmbedding.isOpen_range.isLocallyClosed
  rw [j.denseRange.closure_eq, hr,
    (Homeomorph.Set.univ C.obj.Xbar).isHomeomorph.topologicalKrullDim_eq _] at hC
  refine le_antisymm ((relativeNormalizationMap N G hl).topologicalKrullDim_le.trans hC.le) ?_
  exact hU ▸ i.isOpenEmbedding.isInducing.topologicalKrullDim_le

instance rationalXG_normal : IsNormalScheme (rationalXG N G hl) := by
  have := rationalCoarseOpen_normal N G hl
  have := (rationalCoarseOpen_affine_finiteType N G hl).2
  have := LocallyOfFiniteType.isLocallyNoetherian (rationalCoarseStructure N G hl)
  exact inferInstanceAs (IsNormalScheme (openToProperClosure N G hl).normalization)

instance rationalXG_smooth : Smooth (rationalXGStructure N G hl) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (rationalXGStructure N G hl)
  have : IsRegular (rationalXG N G hl) :=
    .of_isNormalScheme_of_topologicalKrullDim_le_one (rationalXG_dimension N G hl).le
  exact (rationalXGStructure N G hl).smooth_of_isRegularLocalRing_stalk

#print axioms rationalXG_smooth
#print axioms rationalXGOpen_over
#print axioms rationalXG_isProper
#print axioms rationalXGOpen_finite_boundary
#print axioms rationalXG_dimension
end
end Theorem13
