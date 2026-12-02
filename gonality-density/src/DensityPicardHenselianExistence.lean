import DensityPicardSpecializationLifting
import DensityPicardProperChartCoverage
import DensityPicardDivisorSmooth
import DensityPicardSmoothChartGluing
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Relative Picard representability over a Henselian local base

The nonspecial chart of the genus degree has a special-fibre point.
Translations by lifted degree-zero classes cover the residue-field points.
The proper genus-degree divisor scheme then shows that the charts cover
all tests. Translation by the class of a section gives degree zero.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme IsLocalRing

namespace GonalityDensity

noncomputable section

universe u

section Relative

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [IsAlgClosed (ResidueField R)] {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "s₀" => CommRingCat.localClosedPoint (CommRingCat.of R)
local notation "B" => Over.mk (𝟙 S)
local notation "B₀" => Over.mk s₀
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
omit [IsNoetherianRing R] in
private theorem small_closedFibre_picardSections :
    Small.{u} ((PicF).obj.obj (op B₀)) := by
  let K := ResidueField R
  let Y := pullback s₀ f
  let : Y.Over (Spec (.of K)) := ⟨pullback.fst s₀ f⟩
  let q := Y ↘ Spec (.of K)
  have hq : IsPullback (pullback.snd s₀ f) q f s₀ := (IsPullback.of_hasPullback s₀ f).flip
  have : IsProper q := MorphismProperty.of_isPullback hq inferInstance
  have : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback hq inferInstance
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback hq inferInstance
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : Y.IsCurveOver K := Scheme.IsCurveOver.of_smooth K Y
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian K Y
  have : ∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y)) :=
    isDiscreteValuationRing_stalk_of_smooth K
  have : Small.{u} (LineBundleClass Y) :=
    small_of_surjective (SchemeWeilDivisor.toLineBundleClass_surjective
      (Scheme.IsCurveOver.coheight_le_one (k := K) (X := Y)))
  let F (c : LineBundleClass Y) : (PicF).obj.obj (op B₀) :=
    (relativePicardToFppfSheaf f).app (op B₀) (relativePicardAddPresheafMk f (op B₀) c)
  have hF : Function.Surjective F := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f s₀
  exact small_of_surjective hF

omit [IsNoetherianRing R] [IsProper (C ↘ Spec (.of R))] in
set_option backward.isDefEq.respectTransparency false in
/-- The curve has a section over the Henselian base when the residue field
is algebraically closed. -/
theorem exists_section_of_henselian_algClosedResidue :
    ∃ t : S ⟶ C, t ≫ f = 𝟙 S := by
  have : Surjective f := inferInstance
  obtain ⟨t, ht⟩ := ((f).exists_comp_eq_iff_mem_range s₀).mpr ((f).surjective _)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨a, ha, _⟩ := exists_lift_localClosedPoint_of_smooth (.of R) f t ht
  exact ⟨a, ha⟩

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The genus-degree relative Picard functor has a smooth representative
over a Noetherian Henselian local ring with algebraically closed residue field. -/
theorem exists_smooth_picardComponent_genus_of_henselian_algClosedResidue
    (d : ℕ) (hd : ∀ x : S, residueFibreGenus f x = d)
    (θ : (Pic d).toFunctor.obj (op B)) :
    ∃ (P : Over S) (_ : (Pic d).toFunctor.RepresentableBy P), Smooth P.hom := by
  classical
  obtain ⟨H, ⟨r⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π d
  have : IsProper H.hom := isProper_singleDegreeDivisorRepresentative f d r
  have : Smooth H.hom := smooth_singleDegreeDivisorRepresentative f
    (degreeDivisor_isRepresentable_of_finite_to_projectiveLine π) d r
  let W := nonspecialDegreeDivisorOpen π r
  let H_W := Over.mk (W.ι ≫ H.hom)
  let c : (PicF).obj.obj (op H_W) := nonspecialDegreeDivisorOpen_class π r
  let j : H_W ⟶ H := Over.homMk W.ι rfl
  have hc : c ∈ (Pic d).obj (op H_W) :=
    effectiveDivisorPicardClass_mem_degree f (r.homEquiv j)
  let F := (Pic d).toFunctor
  let F₀ := (Pic 0).toFunctor
  have hbase := surjective_reduce_degreeZeroPicard π (hd (IsLocalRing.closedPoint R)).le θ
  have hsmall : Small.{u} ((PicF).obj.obj (op B₀)) := small_closedFibre_picardSections (C := C)
  let i₀ (z : F₀.obj (op B₀)) : (PicF).obj.obj (op B₀) := z.val
  have hi₀ : Function.Injective i₀ := Subtype.val_injective
  have : Small.{u} (F₀.obj (op B₀)) := small_of_injective hi₀
  let I := Shrink.{u} (F₀.obj (op B₀))
  let E : F₀.obj (op B₀) ≃ I := equivShrink _
  let b (i : I) : F₀.obj (op B) := (hbase (E.symm i)).choose
  have hb (i : I) : F₀.map (Over.mkIdTerminal.from B₀).op (b i) = E.symm i :=
    (hbase (E.symm i)).choose_spec
  let e (i : I) : F.obj (op H_W) := ⟨c - picardBaseClass f (b i).val H_W, by
    have hb' : picardBaseClass f (b i).val H_W ∈ (Pic 0).obj (op H_W) :=
      (Pic 0).map (Over.mkIdTerminal.from H_W).op (b i).property
    exact sub_zero (d : ℤ) ▸ sub_mem_relativePicardDegreeFppfSubfunctor_obj f hc hb'⟩
  have he (i : I) {T : Over S} (g : T ⟶ H_W) :
      (F.map g.op (e i)).val = (PicF).obj.map g.op c - picardBaseClass f (b i).val T := by
    change (PicF).obj.map g.op (c - picardBaseClass f (b i).val H_W) = _
    rw [map_sub, picardBaseClass_map]
  let D := r.homEquiv (𝟙 H)
  let v : F.obj (op H) := ⟨effectiveDivisorPicardClass f D, effectiveDivisorPicardClass_mem_degree f D⟩
  have : Smooth H_W.hom := inferInstanceAs (Smooth (W.ι ≫ H.hom))
  have : ∀ _i : I, Smooth H_W.hom := fun _ ↦ inferInstance
  refine exists_smooth_representableBy_over_of_proper_source_and_closedFibre_charts
    (R := R) (G := F) (H := fun _ : I ↦ H_W) e ?_ ?_ ?_ (A := H) v ?_ ?_
  · apply Presieve.isSheaf_of_le _ ?_ (isSheaf_relativePicardDegreeFppfSubfunctor f d)
    intro T Q hQ
    rw [GrothendieckTopology.mem_over_iff] at hQ ⊢
    exact Scheme.zariskiTopology_le_fppfTopology _ hQ
  · intro i T a a' hea
    have h := congrArg Subtype.val hea
    rw [he, he] at h
    exact nonspecialDegreeDivisorOpen_class_injective π r (sub_left_injective h)
  · intro i T z
    let z' : (PicF).obj.obj (op T) := z.val
    obtain ⟨U, hU⟩ := exists_open_nonspecialDegreeDivisor_lift_of_finite_to_projectiveLine π r hd
      (z' + picardBaseClass f (b i).val T)
    refine ⟨U, fun {A} g ↦ ?_⟩
    rw [← hU g]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have h := congrArg Subtype.val ha
      rw [he] at h
      rw [map_add, picardBaseClass_map]
      exact sub_eq_iff_eq_add.mp h
    · rintro ⟨a, ha⟩
      refine ⟨a, Subtype.ext ?_⟩
      change (F.map a.op (e i)).val = (PicF).obj.map g.op z.val
      rw [he, ha, map_add, picardBaseClass_map, add_sub_cancel_right]
  · intro K _ _ s z
    obtain ⟨Q, hQ⟩ := exists_effectiveDivisor_of_geometric_picardDegree s (hd _).le z.val z.property
    let a := r.homEquiv.symm Q
    refine ⟨a, Subtype.ext ?_⟩
    change (PicF).obj.map a.op (effectiveDivisorPicardClass f D) = z.val
    rw [effectiveDivisorPicardClass_map, ← r.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]
    exact hQ
  · intro z
    let z' : (PicF).obj.obj (op B₀) := z.val
    obtain ⟨a⟩ := nonempty_closedFibre_nonspecialDegreeDivisorOpen π r (hd (IsLocalRing.closedPoint R))
    let x := (PicF).obj.map a.op c
    have hx : x ∈ (Pic d).obj (op B₀) := (Pic d).map a.op hc
    have hz : x - z' ∈ (Pic 0).obj (op B₀) := by
      simpa only [sub_self] using sub_mem_relativePicardDegreeFppfSubfunctor_obj f hx z.property
    let i := E ⟨x - z', hz⟩
    have hbi : picardBaseClass f (b i).val B₀ = x - z' := by
      change (F₀.map (Over.mkIdTerminal.from B₀).op (b i)).val = _
      rw [hb, Equiv.symm_apply_apply]
    refine ⟨i, a, Subtype.ext ?_⟩
    rw [he, hbi]
    exact sub_sub_cancel _ _

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The genus-degree Picard component is represented over a Henselian
local ring with algebraically closed residue field. -/
theorem hasPicardComponent_genus_of_henselian_algClosedResidue
    (d : ℕ) (hd : ∀ x : S, residueFibreGenus f x = d)
    (θ : (Pic d).toFunctor.obj (op B)) : HasPicardComponent f (d : ℤ) := by
  obtain ⟨_, r, _⟩ := exists_smooth_picardComponent_genus_of_henselian_algClosedResidue π d hd θ
  exact r.isRepresentable

include π in
set_option backward.isDefEq.respectTransparency false in
/-- Degree zero has a canonical representing group scheme over a Noetherian
Henselian local ring with algebraically closed residue field. -/
theorem hasPicardComponent_zero_of_henselian_algClosedResidue :
    HasPicardComponent f 0 := by
  let d := residueFibreGenus f (IsLocalRing.closedPoint R)
  have : ConnectedSpace ↥S := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  have hd (x : S) : residueFibreGenus f x = d :=
    residueFibreGenus_eq_of_preconnected π x _
  obtain ⟨a, ha⟩ := exists_section_of_henselian_algClosedResidue (R := R) (C := C)
  obtain ⟨θ⟩ := nonempty_relativePicardDegreeOfSection f a ha (d : ℤ)
  let : HasPicardComponent f (d : ℤ) := hasPicardComponent_genus_of_henselian_algClosedResidue π d hd θ
  exact ((picardComponentRepresentableBy f (d : ℤ)).ofIso (picardDegreeTwistIso f θ).symm).isRepresentable

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical degree-zero Picard representative is smooth over the
Henselian local base. -/
theorem smooth_picardComponent_zero_of_henselian_algClosedResidue [HasPicardComponent f 0] :
    Smooth (picardComponent f 0).hom := by
  let d := residueFibreGenus f (IsLocalRing.closedPoint R)
  have : ConnectedSpace ↥S := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  have hd (x : S) : residueFibreGenus f x = d := residueFibreGenus_eq_of_preconnected π x _
  obtain ⟨a, ha⟩ := exists_section_of_henselian_algClosedResidue (R := R) (C := C)
  obtain ⟨θ⟩ := nonempty_relativePicardDegreeOfSection f a ha (d : ℤ)
  obtain ⟨P, r, hP⟩ := exists_smooth_picardComponent_genus_of_henselian_algClosedResidue π d hd θ
  let e := (picardComponentRepresentableBy f 0).uniqueUpToIso
    (r.ofIso (picardDegreeTwistIso f θ).symm)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).hom)
  rw [← Over.w e.hom]
  infer_instance

end Relative

#print axioms exists_section_of_henselian_algClosedResidue
#print axioms exists_smooth_picardComponent_genus_of_henselian_algClosedResidue
#print axioms hasPicardComponent_genus_of_henselian_algClosedResidue
#print axioms hasPicardComponent_zero_of_henselian_algClosedResidue
#print axioms smooth_picardComponent_zero_of_henselian_algClosedResidue

end
end GonalityDensity
