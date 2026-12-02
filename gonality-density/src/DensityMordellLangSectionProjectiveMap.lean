import DensityMordellLangGeneratingSectionRatios
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# A projective map from generating sections

Each chart uses ordinary evaluation at section ratios, normalized by a
basis section. The native rescaling theorem makes the chart morphisms
agree scheme-theoretically on overlaps.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Opposite HomogeneousLocalization MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable {I : Type u} (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤))

local notation "H" => MvPolynomial.homogeneousSubmodule I k
local notation "S" => Spec (CommRingCat.of k)

private theorem mem_grade_coord (i : I) : MvPolynomial.X i ∈ H 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k i)

/-- Polynomial coordinates evaluated at regular ratios of sections with a common denominator. -/
def sectionRatioEval {U : X.Opens} (i : I) (hi : U ≤ L.obj.nonvanishingLocus (s i)) :
    MvPolynomial I k →+* Γ(X, U) :=
  MvPolynomial.eval₂Hom ((X.baseRingToStructurePresheaf k).app (op U)).hom
    (fun j => sectionRatio L (s i) (s j) hi)

@[simp]
theorem sectionRatioEval_coord {U : X.Opens} (i j : I) (hi : U ≤ L.obj.nonvanishingLocus (s i)) :
    sectionRatioEval (k := k) L s i hi (MvPolynomial.X j) = sectionRatio L (s i) (s j) hi := by
  simp [sectionRatioEval]

@[simp]
theorem sectionRatioEval_denom {U : X.Opens} (i : I) (hi : U ≤ L.obj.nonvanishingLocus (s i)) :
    sectionRatioEval (k := k) L s i hi (MvPolynomial.X i) = 1 := by simp

theorem sectionRatioEval_restrict {U V : X.Opens} (i : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.comp (sectionRatioEval (k := k) L s i hi) =
      sectionRatioEval (k := k) L s i (h.trans hi) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, sectionRatioEval, MvPolynomial.coe_eval₂Hom, eval₂_C]
    have hh := (X.baseRingToStructurePresheaf k).naturality (homOfLE h).op
    exact congrArg (fun f : CommRingCat.of k ⟶ Γ(X, V) => f.hom a) hh.symm
  · intro j
    simp only [RingHom.comp_apply, sectionRatioEval_coord, sectionRatio_restrict]

theorem sectionRatioEval_rescale {U : X.Opens} (i j : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) (hj : U ≤ L.obj.nonvanishingLocus (s j)) :
    ∃ c : Γ(X, U)ˣ, ∀ n, ∀ a ∈ H n,
      sectionRatioEval (k := k) L s j hj a = c ^ n * sectionRatioEval (k := k) L s i hi a := by
  let u := isUnit_sectionRatio L (s j) (s i) hj hi
  refine ⟨u.unit, fun n a ha => ?_⟩
  have hRat (l : I) : sectionRatio L (s j) (s l) hj =
      (u.unit : Γ(X, U)) * sectionRatio L (s i) (s l) hi := by
    rw [IsUnit.unit_spec, sectionRatio_mul]
  let R := ((X.baseRingToStructurePresheaf k).app (op U)).hom
  change MvPolynomial.eval₂ R _ a = _ * MvPolynomial.eval₂ R _ a
  conv_lhs => rw [show (fun l => sectionRatio L (s j) (s l) hj) =
      (u.unit : Γ(X, U)) • (fun l => sectionRatio L (s i) (s l) hi) from funext hRat]
  simp only [← MvPolynomial.eval_map]
  exact ((MvPolynomial.mem_homogeneousSubmodule _ _).mp ha).map R |>.eval_smul _ _

private theorem sectionRatioEval_map_irrelevant {U : X.Opens} (i : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) :
    (HomogeneousIdeal.irrelevant H).toIdeal.map (sectionRatioEval (k := k) L s i hi) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← sectionRatioEval_denom (k := k) L s i hi]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem H one_pos (mem_grade_coord (k := k) i))

/-- The local projective map on an arbitrary open where the selected section is a basis. -/
def sectionProjectiveChart {U : X.Opens} (i : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) : U.toScheme ⟶ Proj H :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift H (sectionRatioEval (k := k) L s i hi)
    (sectionRatioEval_denom (k := k) L s i hi ▸ isUnit_one))) ≫
    Proj.awayι H (MvPolynomial.X i) (mem_grade_coord (k := k) i) one_pos

theorem sectionProjectiveChart_restrict {U V : X.Opens} (i : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) (h : V ≤ U) :
    X.homOfLE h ≫ sectionProjectiveChart (k := k) L s i hi =
      sectionProjectiveChart (k := k) L s i (h.trans hi) := by
  unfold sectionProjectiveChart
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc V U h, ← Spec.map_comp_assoc]
  have hRing : CommRingCat.ofHom (Away.lift H (sectionRatioEval (k := k) L s i hi)
        (sectionRatioEval_denom (k := k) L s i hi ▸ isUnit_one)) ≫
      X.presheaf.map (homOfLE h).op =
      CommRingCat.ofHom (Away.lift H (sectionRatioEval (k := k) L s i (h.trans hi))
        (sectionRatioEval_denom (k := k) L s i (h.trans hi) ▸ isUnit_one)) := by
    apply CommRingCat.hom_ext
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_homogeneousLocalizationAwayLift]
    congr 1
    exact sectionRatioEval_restrict (k := k) L s i hi h
  rw [hRing]

theorem sectionProjectiveChart_agree {U : X.Opens} (i j : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) (hj : U ≤ L.obj.nonvanishingLocus (s j)) :
    sectionProjectiveChart (k := k) L s i hi = sectionProjectiveChart (k := k) L s j hj := by
  unfold sectionProjectiveChart
  rw [← Proj.fromOfGlobalSections_Spec_eq_awayLift (𝒜 := H) (sectionRatioEval (k := k) L s i hi)
      (sectionRatioEval_map_irrelevant (k := k) L s i hi) one_pos (mem_grade_coord (k := k) i),
    ← Proj.fromOfGlobalSections_Spec_eq_awayLift (𝒜 := H) (sectionRatioEval (k := k) L s j hj)
      (sectionRatioEval_map_irrelevant (k := k) L s j hj) one_pos (mem_grade_coord (k := k) j)]
  congr 1
  obtain ⟨c, hc⟩ := sectionRatioEval_rescale (k := k) L s i j hi hj
  let f := (Scheme.ΓSpecIso Γ(X, U)).inv.hom
  symm
  apply TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling H _ _ (c.map f)
  intro n a ha
  change f (sectionRatioEval (k := k) L s j hj a) = _ * f (sectionRatioEval (k := k) L s i hi a)
  rw [hc n a ha, map_mul, map_pow, Units.coe_map]
  rfl

theorem sectionProjectiveChart_preimage {U : X.Opens} (i j : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) :
    sectionProjectiveChart (k := k) L s i hi ⁻¹ᵁ Proj.basicOpen H (MvPolynomial.X j) =
      U.ι ⁻¹ᵁ L.obj.nonvanishingLocus (s j) := by
  let f := sectionRatioEval (k := k) L s i hi
  have hf : f (MvPolynomial.X i) = 1 := sectionRatioEval_denom (k := k) L s i hi
  have hv : Away.lift H f (hf ▸ isUnit_one) (awayXRatio i j) = f (MvPolynomial.X j) :=
    by simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X] using
      DFunLike.congr_fun (RingHom.lift_comp_aeval_awayXRatio f i hf) (MvPolynomial.X j)
  unfold sectionProjectiveChart
  simp only [Scheme.Hom.comp_preimage]
  rw [Proj.awayι_preimage_basicOpen H (mem_grade_coord (k := k) i) one_pos (mem_grade_coord (k := k) j) one_pos,
    isLocalizationElem_X, SpecMap_preimage_basicOpen,
    CommRingCat.ofHom_apply, hv, sectionRatioEval_coord, Scheme.Opens.toSpecΓ_preimage_basicOpen,
    basicOpen_sectionRatio]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The projective map of a family of sections whose nonvanishing opens cover the scheme. -/
def sectionProjectiveMap (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) : X ⟶ Proj H := by
  let U (i : I) := L.obj.nonvanishingLocus (s i)
  let 𝒰 := X.openCoverOfIsOpenCover U (.mk hCover)
  refine 𝒰.glueMorphisms (fun i => sectionProjectiveChart (k := k) L s i le_rfl) ?_
  intro i j
  change pullback.fst (U i).ι (U j).ι ≫ sectionProjectiveChart (k := k) L s i le_rfl =
    pullback.snd (U i).ι (U j).ι ≫ sectionProjectiveChart (k := k) L s j le_rfl
  let e := (isPullback_opens_inf (U i) (U j)).isoPullback
  apply (cancel_epi e.hom).mp
  simp only [e, IsPullback.isoPullback_hom_fst_assoc,
    IsPullback.isoPullback_hom_snd_assoc, sectionProjectiveChart_restrict]
  exact sectionProjectiveChart_agree (k := k) L s i j inf_le_left inf_le_right

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem ι_sectionProjectiveMap (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (i : I) :
    (L.obj.nonvanishingLocus (s i)).ι ≫ sectionProjectiveMap (k := k) L s hCover =
      sectionProjectiveChart (k := k) L s i le_rfl := by
  rw [sectionProjectiveMap]
  change (X.openCoverOfIsOpenCover (fun j => L.obj.nonvanishingLocus (s j)) (.mk hCover)).f i ≫ _ = _
  rw [Scheme.Cover.ι_glueMorphisms]

set_option backward.isDefEq.respectTransparency false in
theorem sectionProjectiveMap_preimage (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (j : I) :
    sectionProjectiveMap (k := k) L s hCover ⁻¹ᵁ Proj.basicOpen H (MvPolynomial.X j) =
      L.obj.nonvanishingLocus (s j) := by
  ext x
  obtain ⟨i, hx⟩ := Opens.mem_iSup.mp (hCover.symm ▸ (Opens.mem_top x))
  let x' : (L.obj.nonvanishingLocus (s i)).toScheme := ⟨x, hx⟩
  change sectionProjectiveMap (k := k) L s hCover ((L.obj.nonvanishingLocus (s i)).ι x') ∈
    Proj.basicOpen H (MvPolynomial.X j) ↔ x ∈ L.obj.nonvanishingLocus (s j)
  rw [← Scheme.Hom.comp_apply, ι_sectionProjectiveMap, ← Scheme.Hom.mem_preimage,
    sectionProjectiveChart_preimage]
  rfl

end
end GonalityDensity

#print axioms GonalityDensity.sectionProjectiveMap
#print axioms GonalityDensity.sectionProjectiveMap_preimage
