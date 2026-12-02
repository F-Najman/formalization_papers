import DensityCartierComponents
import DensityWeightedGeometricScaling
import TauCeti.AlgebraicGeometry.Morphisms.Affine.QuasiAffine
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# A polarized flag meets every closed subscheme of sufficient dimension

An ample Cartier cut of a projective scheme lowers the dimension of
a closed subscheme by at most one. Iterate this along the actual flag
to get a point in the intersection with a prespecified fibre divisor.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency false in
/-- The divisor of an ample Cartier ideal on a positive-dimensional
projective scheme is nonempty. -/
theorem nonempty_of_ample_effectiveCartier
    {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hAmple : ((LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹).IsAmple)
    (hDim : 0 < topologicalKrullDim Y) :
    Nonempty J.subscheme := by
  by_contra h
  have hEmpty : (J.support : Set Y) = ∅ := by
    rw [← J.range_subschemeι]
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, _⟩ ↦ h ⟨x⟩
  have hTop : J = ⊤ := (support_eq_bot_iff (I := J)).mp (SetLike.coe_injective hEmpty)
  subst J
  simp only [LineBundleClass.mk_toInvertibleSheaf_top, inv_one] at hAmple
  have : Y.IsQuasiAffine := LineBundleClass.isAmple_one_iff.mp hAmple
  let f := Y ↘ Spec (.of K)
  have : IsProper f := inferInstanceAs (IsProper (Y ↘ Spec (.of K)))
  have : IsAffineHom f := IsAffineHom.of_universallyClosed_of_isQuasiAffine f
  have : IsIntegralHom f := IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr
    ⟨inferInstance, inferInstance⟩
  have : IsFinite f := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mpr
    ⟨inferInstance, inferInstance⟩
  exact hDim.not_ge (f.topologicalKrullDim_le.trans (topologicalKrullDim_zero_of_discreteTopology _))

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty Cartier cut of an integral finite-type scheme over a field
lowers its dimension by at most one. -/
theorem topologicalKrullDim_le_cartier_add_one
    {K : Type u} [Field K] {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier) [Nonempty J.subscheme] :
    topologicalKrullDim Y ≤ topologicalKrullDim J.subscheme + 1 := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  obtain ⟨x⟩ := ‹Nonempty J.subscheme›
  obtain ⟨y, hy, _⟩ := TauCeti.bijOn_closure_singleton_genericPoints.surjOn
    (irreducibleComponent_mem_irreducibleComponents x)
  have hc := coheight_component_of_effectiveCartier J hJ hy
  have hformula := coheight_add_height_eq_topologicalKrullDim K (J.subschemeι y)
  rw [hc, height_eq_topologicalKrullDim_closure_singleton, add_comm] at hformula
  rw [← hformula]
  change topologicalKrullDim ↥(closure {J.subschemeι y}) + ((1 : ℕ) : WithBot ℕ∞) ≤ _
  apply (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mpr
  have hsub : closure ({J.subschemeι y} : Set Y) ⊆ Set.range J.subschemeι :=
    J.subschemeι.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨y, rfl⟩)
  exact ((IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans_eq
    (topologicalKrullDim_range_of_isPreimmersion J.subschemeι)

set_option backward.isDefEq.respectTransparency false in
/-- An ample Cartier cut leaves a closed subscheme of dimension greater than
m with dimension at least m, even if the closed subscheme is nonreduced. -/
theorem topologicalKrullDim_cartier_overlap_ge_of_ample
    {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    {I D : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hAmple : ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹).IsAmple) {m : ℕ}
    (hDim : (m : WithBot ℕ∞) < topologicalKrullDim D.subscheme) :
    (m : WithBot ℕ∞) ≤ topologicalKrullDim (I.comap D.subschemeι).subscheme := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents] at hDim
  obtain ⟨W, hWdim⟩ := lt_iSup_iff.mp hDim
  let Wc : Closeds D.subscheme := ⟨W.val, isClosed_of_mem_irreducibleComponents _ W.property⟩
  let Er := vanishingIdeal Wc
  let Z := Er.subscheme
  let j := Er.subschemeι
  have hr : Set.range j = W.val := by
    rw [Er.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have hZdim : (m : WithBot ℕ∞) < topologicalKrullDim Z := by
    rwa [← topologicalKrullDim_range_of_isPreimmersion j, hr]
  have : IrreducibleSpace Z := by
    apply j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
    rw [hr]
    exact Subtype.irreducibleSpace W.property.1
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced _
  let J := I.comap D.subschemeι
  let G := J.comap j
  let ι := subschemeMap G J j (J.le_map_comap j)
  have : IsClosedImmersion ι := MorphismProperty.of_isPullback
    (J.isPullback_comap_subschemeι j) inferInstance
  apply le_trans ?_ ι.topologicalKrullDim_le
  by_cases hg : genericPoint Z ∈ G.support
  · have hFull : (G.support : Set Z) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ (genericPoint_specializes y).mem_closed G.support.isClosed hg
    rw [← topologicalKrullDim_range_of_isPreimmersion G.subschemeι, G.range_subschemeι, hFull,
      (Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq]
    exact hZdim.le
  have hEq : G = I.comap (j ≫ D.subschemeι) := by rw [comap_comp]
  have hG : G.IsEffectiveCartier := by
    rw [hEq]
    apply hI.comap_of_isIntegral
    have hgen : genericPoint Z ∉ ((I.comap (j ≫ D.subschemeι)).support : Set Z) := hEq ▸ hg
    change (j ≫ D.subschemeι) (genericPoint Z) ∉ (I.support : Set Y)
    simpa only [support_comap, Closeds.coe_preimage, Set.mem_preimage] using hgen
  have hF : (j ≫ D.subschemeι).IsOver (Spec (.of K)) := inferInstance
  have : Z.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K (j ≫ D.subschemeι)
  have haG : ((LineBundleClass.mk hG.toInvertibleSheaf)⁻¹).IsAmple := by
    have hCart : (I.comap (j ≫ D.subschemeι)).IsEffectiveCartier := hEq ▸ hG
    have h := hAmple.pullback (j ≫ D.subschemeι)
    rw [LineBundleClass.pullback_inv, hI.pullback_mk_toInvertibleSheaf hCart,
      LineBundleClass.mk_toInvertibleSheaf_congr _ _ hEq.symm] at h
    exact h
  have : Nonempty G.subscheme := nonempty_of_ample_effectiveCartier (K := K) hG haG
    (lt_of_le_of_lt (by positivity) hZdim)
  by_contra! h
  have hle := ENat.WithBot.add_one_le_natCast_iff.mpr h
  exact hZdim.not_ge ((topologicalKrullDim_le_cartier_add_one (K := K) hG).trans hle)

/-- The two orders of pulling back closed subschemes give isomorphic
intersection schemes. -/
def cartierOverlapSwap {Y : Scheme.{u}} (I D : Y.IdealSheafData) :
    (I.comap D.subschemeι).subscheme ≅ (D.comap I.subschemeι).subscheme :=
  (I.isPullback_comap_subschemeι D.subschemeι).isoPullback ≪≫
    (D.isPullback_comap_subschemeι I.subschemeι).flip.isoPullback.symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of a closed subscheme along an ample polarized flag has
dimension at least its original dimension minus the number of cuts. -/
theorem PolarizedCartierFlag.topologicalKrullDim_comap_ge
    {K : Type u} [Field K] {A B : Scheme.{u}} [A.Over (Spec (.of K))] [A.IsProjectiveOver K]
    {H : LineBundleClass A} (hH : H.IsAmple) {i : B ⟶ A} {n : ℕ}
    (F : PolarizedCartierFlag H B i n) (D : A.IdealSheafData)
    (m : ℕ) (hdim : ((n + m : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim D.subscheme) :
    (m : WithBot ℕ∞) ≤ topologicalKrullDim (D.comap i).subscheme := by
  induction F generalizing m with
  | base =>
    have hid : D.comap (𝟙 A) = D := by simp
    rw [hid]
    simpa only [Nat.zero_add] using hdim
  | @cut Y j n F I hI hclass ih =>
    let : Y.Over (Spec (.of K)) := ⟨j ≫ (A ↘ Spec (.of K))⟩
    have : j.IsOver (Spec (.of K)) := ⟨rfl⟩
    have : IsClosedImmersion j := F.isClosedImmersion
    have : Y.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K j
    have ha : ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹).IsAmple := hclass ▸ hH.pullback j
    have hPrev : (((m + 1 : ℕ) : WithBot ℕ∞)) ≤ topologicalKrullDim (D.comap j).subscheme :=
      ih (m + 1) (by
        rw [show n + (m + 1) = (n + 1) + m by omega]
        exact hdim)
    have hm : (m : WithBot ℕ∞) < (((m + 1 : ℕ) : WithBot ℕ∞)) := by
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
    have hCut := topologicalKrullDim_cartier_overlap_ge_of_ample (K := K) (D := D.comap j) hI ha
      (hm.trans_le hPrev)
    rw [comap_comp]
    exact hCut.trans (cartierOverlapSwap I (D.comap j)).hom.topologicalKrullDim_le

/-- Every closed subscheme with dimension at least the length of an ample
polarized flag meets the final section. -/
theorem PolarizedCartierFlag.nonempty_comap_of_dim_ge
    {K : Type u} [Field K] {A B : Scheme.{u}} [A.Over (Spec (.of K))] [A.IsProjectiveOver K]
    {H : LineBundleClass A} (hH : H.IsAmple) {i : B ⟶ A} {n : ℕ}
    (F : PolarizedCartierFlag H B i n) (D : A.IdealSheafData)
    (hdim : (n : WithBot ℕ∞) ≤ topologicalKrullDim D.subscheme) :
    Nonempty (D.comap i).subscheme := by
  have h := F.topologicalKrullDim_comap_ge (K := K) hH D 0 (by simpa only [Nat.add_zero] using hdim)
  rcases isEmpty_or_nonempty (D.comap i).subscheme with hEmpty | hNonempty
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds (D.comap i).subscheme) :=
      ⟨fun Z ↦ hEmpty.false Z.isIrreducible.nonempty.some⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot] at h
    exact ((not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞))) h).elim
  · exact hNonempty

#print axioms nonempty_of_ample_effectiveCartier
#print axioms topologicalKrullDim_le_cartier_add_one
#print axioms topologicalKrullDim_cartier_overlap_ge_of_ample
#print axioms PolarizedCartierFlag.nonempty_comap_of_dim_ge

end
end GonalityDensity
