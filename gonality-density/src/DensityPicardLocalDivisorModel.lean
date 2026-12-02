import DensityPicardArbitraryBaseCartier
import DensityPicardEvaluationNaturality
import DensityPicardNonspecialFieldDivisor
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

/-!
# Divisors from globally generated line bundles on arbitrary tests

Over a smooth family with integral fibres, a globally generated line bundle
is locally the divisor line bundle of a relative effective Cartier divisor.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules Scheme.IdealSheafData

namespace GonalityDensity

noncomputable section

universe u

private theorem pullback_map_section_ne_zero_of_mem_nonvanishingLocus
    {X Y : Scheme.{u}} (g : Y ⟶ X) (L : InvertibleSheaf X)
    (σ : Γ(L.obj, ⊤)) {y : Y} (hy : g y ∈ L.obj.nonvanishingLocus σ) :
    (Scheme.Modules.pullback g).map (L.obj.unitHomEquivTop.symm σ) ≠ 0 := by
  intro h
  let P := SheafOfModules.unit X.ringCatSheaf
  let s : Quiver.Hom (V := X.Modules) P L.obj := L.obj.unitHomEquivTop.symm σ
  have hs : s.app ⊤ (1 : Γ(X, ⊤)) = σ :=
    (Scheme.Modules.unitHomEquivTop_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hnat := g.pullbackSections_naturality P ⊤ s (1 : Γ(X, ⊤))
  change (Scheme.Modules.pullback g).map s = 0 at h
  rw [hs, h, Scheme.Modules.Hom.zero_app] at hnat
  have hz : g.pullbackSections L.obj ⊤ σ = 0 := hnat.symm
  have hx : y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
      (g.pullbackSections L.obj ⊤ σ) := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections]
    exact hy
  rw [hz, nonvanishingLocus_zero] at hx
  exact hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- For a globally generated line bundle, near each base point its actual
pullback is the dual of the invertible ideal of a relative Cartier divisor. -/
theorem exists_open_cartierIdeal_of_globallyGenerated
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] [GeometricallyIntegral f]
    (Y : S.Opens → Scheme.{u}) (q : ∀ U, Y U ⟶ U.toScheme) (g : ∀ U, Y U ⟶ X)
    (H : ∀ U, IsPullback (g U) (q U) f U.ι)
    (L : InvertibleSheaf X) (hL : L.IsGloballyGenerated) (t : S) :
    ∃ (U : S.Opens) (_ : t ∈ U)
      (I : (Y U).IdealSheafData)
      (hI : I.IsRelativeEffectiveCartier (q U)),
      LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf.dual =
        LineBundleClass.pullback (g U) (LineBundleClass.mk L) := by
  obtain ⟨x, hx⟩ := Surjective.surj («f» := f) t
  obtain ⟨σ, hxσ⟩ := hL x
  let P : InvertibleSheaf X := ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩
  let s : P.obj ⟶ L.obj := L.obj.unitHomEquivTop.symm σ
  let U : S.Opens := ⟨f '' (L.obj.nonvanishingLocus σ : Set X),
    f.isOpenMap _ (L.obj.nonvanishingLocus σ).isOpen⟩
  have ht : t ∈ U := ⟨x, hxσ, hx⟩
  let Y₀ := Y U
  let q₀ : Y₀ ⟶ U.toScheme := q U
  let g₀ : Y₀ ⟶ X := g U
  have H₀ : IsPullback g₀ q₀ f U.ι := H U
  have : Smooth q₀ := MorphismProperty.of_isPullback H₀ inferInstance
  have : GeometricallyIntegral q₀ := MorphismProperty.of_isPullback H₀ inferInstance
  let P' := (InvertibleSheaf.pullback g₀).obj P
  let L' := (InvertibleSheaf.pullback g₀).obj L
  let s' : P'.obj ⟶ L'.obj := (Scheme.Modules.pullback g₀).map s
  let D := P'.tensorProduct L'.dual
  let φ : D.obj ⟶ 𝟙_ Y₀.Modules := InvertibleSheaf.twistedToUnit P' L' s'
  have hs (v : U.toScheme) : (Scheme.Modules.pullback (q₀.fiberι v)).map s' ≠ 0 := by
    obtain ⟨x, hxσ, hxv⟩ : U.ι v ∈ f '' (L.obj.nonvanishingLocus σ : Set X) := v.2
    obtain ⟨y, hy₁, hy₂⟩ := Scheme.exists_preimage_of_isPullback H₀ x v hxv
    obtain ⟨w, hw⟩ : y ∈ Set.range (q₀.fiberι v) := by
      rw [q₀.range_fiberι]
      exact hy₂
    have hmem : (q₀.fiberι v ≫ g₀) w ∈ L.obj.nonvanishingLocus σ := by
      change g₀ (q₀.fiberι v w) ∈ L.obj.nonvanishingLocus σ
      rwa [hw, hy₁]
    intro hz
    exact pullback_map_section_ne_zero_of_mem_nonvanishingLocus (q₀.fiberι v ≫ g₀) L σ hmem
      ((pullback_comp_map_eq_zero_iff (q₀.fiberι v) g₀ s).mpr hz)
  have hφ (v : U.toScheme) : (Scheme.Modules.pullback (q₀.fiberι v)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (q₀.fiberι v)).hom ≠ 0 :=
    pullback_twistedToUnit_ne_zero (q₀.fiberι v) P' L' s' (hs v)
  have hI := isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero_of_smooth q₀ D φ hφ
  refine ⟨U, ht, φ.imageIdealSheaf, hI, ?_⟩
  rw [← LineBundleClass.inv_mk, mk_evaluation_divisor_ideal_eq φ hI.isEffectiveCartier]
  change (LineBundleClass.mk (P'.tensorProduct L'.dual))⁻¹ =
    LineBundleClass.pullback g₀ (LineBundleClass.mk L)
  have hp : LineBundleClass.mk P = 1 := by
    rw [← LineBundleClass.mk_trivial]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨
      (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).symm ≪≫
        eqToIso (InvertibleSheaf.trivial_obj X).symm⟩
  have hp' : LineBundleClass.mk P' = 1 := by
    change LineBundleClass.mk ((InvertibleSheaf.pullback g₀).obj P) = 1
    rw [← LineBundleClass.pullback_mk, hp, LineBundleClass.pullback_one]
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, hp', one_mul, inv_inv,
    LineBundleClass.pullback_mk]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Near any point of an arbitrary test, a globally generated line bundle
is the line bundle of an actual relative effective divisor of fixed degree. -/
theorem exists_local_degreeDivisor_of_globallyGenerated
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    {T : Over S} (L : InvertibleSheaf (pullback T.hom f))
    (hL : L.IsGloballyGenerated) (t : T.left) :
    ∃ (V : Over S) (a : V ⟶ T) (_ : IsOpenImmersion a.left)
      (_ : t ∈ Set.range a.left) (d : ℕ)
      (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op V)),
      LineBundleClass.mk (effectiveDivisorAssociatedLineBundle f D) =
        LineBundleClass.pullback ((Over.pullback f).map a).left (LineBundleClass.mk L) := by
  let q := pullback.fst T.hom f
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 (pullback.fst T.hom f)
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.fst T.hom f))
  let T_U (U : T.left.Opens) : Over S := Over.mk (U.ι ≫ T.hom)
  let a_U (U : T.left.Opens) : T_U U ⟶ T := Over.homMk U.ι rfl
  let Y (U : T.left.Opens) := pullback (T_U U).hom f
  let q_U (U : T.left.Opens) : Y U ⟶ U.toScheme := pullback.fst (T_U U).hom f
  let g_U (U : T.left.Opens) : Y U ⟶ pullback T.hom f := ((Over.pullback f).map (a_U U)).left
  have H (U : T.left.Opens) : IsPullback (g_U U) (q_U U) q U.ι :=
    Over.isPullback_pullback_map_left f (a_U U)
  obtain ⟨U, ht, I, hI, hLI⟩ := exists_open_cartierIdeal_of_globallyGenerated q Y q_U g_U H L hL t
  let V₀ : Over S := T_U U
  let a₀ : V₀ ⟶ T := a_U U
  let n := I.subschemeι ≫ q_U U
  have : Smooth (q_U U) := MorphismProperty.of_isPullback (H U) inferInstance
  have : LocallyOfFinitePresentation (q_U U) := inferInstance
  have : RelativeDimensionLE 1 (q_U U) := inferInstanceAs
    (RelativeDimensionLE 1 (pullback.fst V₀.hom f))
  have : IsProper n := inferInstanceAs (IsProper (I.subschemeι ≫ pullback.fst V₀.hom f))
  have : Flat (I.subschemeι ≫ q_U U) := hI.flat
  have : IsFinite (I.subschemeι ≫ q_U U) := hI.isFinite_iff_isProper.mpr inferInstance
  let d := n.finrank ⟨t, ht⟩
  let W : V₀.left.Opens := ⟨{v : V₀.left | n.finrank v = d},
    (IsLocallyConstant.iff_isOpen_fiber.mp hI.isLocallyConstant_finrank) d⟩
  let V : Over S := Over.mk (W.ι ≫ V₀.hom)
  let b : V ⟶ V₀ := Over.homMk W.ι rfl
  let a := b ≫ a₀
  have ha : IsOpenImmersion a.left := inferInstanceAs (IsOpenImmersion (W.ι ≫ U.ι))
  have hta : t ∈ Set.range a.left := ⟨⟨⟨t, ht⟩, rfl⟩, rfl⟩
  let j := ((Over.pullback f).map b).left
  let J := I.comap j
  have H' : IsPullback j (pullback.fst V.hom f) (q_U U) W.ι :=
    Over.isPullback_pullback_map_left f b
  have hJ := hI.comap_of_isPullback H'
  have hdeg : (J.subschemeι ≫ pullback.fst V.hom f).finrank = fun _ ↦ d := by
    funext v
    exact (I.finrank_comap_of_isPullback _ _ _ _ H' v).trans v.2
  let D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op V) :=
    ⟨⟨J, (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mpr hJ⟩, hdeg⟩
  refine ⟨V, a, ha, hta, d, D, ?_⟩
  change LineBundleClass.mk hJ.isEffectiveCartier.toInvertibleSheaf.dual =
    LineBundleClass.pullback ((Over.pullback f).map a).left (LineBundleClass.mk L)
  have hPull : LineBundleClass.pullback j
      (LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf.dual) =
      LineBundleClass.mk hJ.isEffectiveCartier.toInvertibleSheaf.dual := by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      IsEffectiveCartier.pullback_mk_toInvertibleSheaf hI.isEffectiveCartier hJ.isEffectiveCartier]
  rw [← hPull, hLI, LineBundleClass.pullback_comp]
  exact congrArg (fun m ↦ LineBundleClass.pullback m (LineBundleClass.mk L))
    ((congrArg Over.Hom.left ((Over.pullback f).map_comp b a₀)).symm)

#print axioms exists_open_cartierIdeal_of_globallyGenerated
#print axioms exists_local_degreeDivisor_of_globallyGenerated

end
end GonalityDensity
