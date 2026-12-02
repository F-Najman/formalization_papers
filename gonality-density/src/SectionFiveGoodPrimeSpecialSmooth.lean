import SectionFiveGoodPrimeGeneric
import TauCeti.AlgebraicGeometry.Fibers
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # A special-fibre criterion for good reduction at arbitrary level -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel

namespace SectionFive.GoodPrime

noncomputable section

variable (p : ℕ) [Fact p.Prime] (N : ℕ) [NeZero N] (hp : ¬ p ∣ N)

local notation "R" => DVR p

abbrev special := fieldFibre p N hp (reduction p)

abbrev specialStructure : special p N hp ⟶ baseField (ZMod p) :=
  fieldFibreStructure p N hp (reduction p)

set_option backward.isDefEq.respectTransparency false in
/-- The closed fibre is connected at any level at least four prime to `p`. -/
theorem special_connected (hN : 4 ≤ N) : ConnectedSpace (special p N hp) := by
  let : Algebra R (ZMod p) := (reduction p).toAlgebra
  let f := modelStructure p N hp
  let _ : (model p N hp).Over (Spec (.of R)) := ⟨f⟩
  have : IsProper ((model p N hp) ↘ Spec (.of R)) := (model_proper_flat p N hp hN).1
  have : Flat ((model p N hp) ↘ Spec (.of R)) := (model_proper_flat p N hp hN).2
  let j := modelJMap p N hp
  have : IsFinite j := modelJMap_isFinite p N hp hN
  have : j.IsOver (Spec (.of R)) := ⟨modelJMap_comp p N hp⟩
  let η := fieldBase p (algebraMap R ℚ)
  let e := pullbackSymmetry f η
  have he : e.hom ≫ genericStructure N p hp = pullback.snd f η :=
    pullbackSymmetry_hom_comp_fst f η
  have : GeometricallyIntegral (pullback.snd ((model p N hp) ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R ℚ)))) := by
    change GeometricallyIntegral (pullback.snd f η)
    rw [← he, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
    exact (generic_good N p hp hN).2.2
  have h := finiteToProjectiveLine_principalClosedFiber_connectedSpace R ℚ j (reduction_surjective p)
  exact (pullbackSymmetry f (fieldBase p (reduction p))).hom.homeomorph.connectedSpace_iff.mp h

/-- A smooth special fibre of the arithmetic normalization is geometrically integral. -/
theorem special_geometricallyIntegral_of_smooth (hN : 4 ≤ N) (hs : Smooth (specialStructure p N hp)) :
    GeometricallyIntegral (specialStructure p N hp) := by
  have := special_connected p N hp hN
  obtain ⟨a, ha⟩ := exists_model_section N p hp hN
  let b := fieldBase p (reduction p)
  let s : baseField (ZMod p) ⟶ special p N hp :=
    pullback.lift (𝟙 _) (b ≫ a) (by rw [Category.id_comp, Category.assoc, ha, Category.comp_id])
  exact Smooth.geometricallyIntegral_of_section
    (show s ≫ specialStructure p N hp = 𝟙 _ from pullback.lift_fst _ _ _)

include hp in
omit [NeZero N] in
private theorem level_nonzero_field {K : Type} [Field K] (a : DVR p →+* K) : (N : K) ≠ 0 := by
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ)
  exact (show IsUnit (N : K) from by
    simpa only [map_natCast] using (h.map (coefficientMap p N hp)).map a).ne_zero

private theorem field_properties_iff {K : Type} [Field K] (a : R →+* K) (hK : (N : K) ≠ 0) :
    (Smooth (fieldFibreStructure p N hp a) ∧ GeometricallyIntegral (fieldFibreStructure p N hp a)) ↔
      (Smooth (modularJLineFiberStructure N K hK) ∧ GeometricallyIntegral (modularJLineFiberStructure N K hK)) := by
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth)
  rw [← fieldFibreIso_comp p N hp a hK, MorphismProperty.cancel_left_of_respectsIso @Smooth,
    MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]

private theorem field_properties (hN : 4 ≤ N) (hs : Smooth (specialStructure p N hp))
    {K : Type} [Field K] (a : R →+* K) :
    Smooth (fieldFibreStructure p N hp a) ∧ GeometricallyIntegral (fieldFibreStructure p N hp a) := by
  let hK := level_nonzero_field p N hp a
  apply (field_properties_iff p N hp a hK).mpr
  by_cases hb : RingHom.ker a = ⊥
  · let : Algebra R K := a.toAlgebra
    have : CharZero K := charZero_of_injective_algebraMap
      (show Function.Injective (algebraMap R K) from (RingHom.injective_iff_ker_eq_bot a).mpr hb)
    let a₀ := algebraMap R ℚ
    let h₀ := level_nonzero_field p N hp a₀
    obtain ⟨hs₀, _, hi₀⟩ := generic_good N p hp hN
    have : Smooth (genericStructure N p hp) := SmoothOfRelativeDimension.smooth 1 _
    have H := (field_properties_iff p N hp a₀ h₀).mp ⟨this, hi₀⟩
    let pb := modularJLineFiberMapOfField_isPullback N (algebraMap ℚ K) h₀ hK
    exact ⟨MorphismProperty.of_isPullback pb H.1, MorphismProperty.of_isPullback pb H.2⟩
  · have hP : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
    have hm : RingHom.ker a = maximalIdeal R := IsLocalRing.eq_maximalIdeal (hP.isMaximal hb)
    let d : ZMod p →+* K :=
      (Ideal.Quotient.lift (maximalIdeal R) a (le_of_eq hm.symm)).comp (residueFieldIso p).symm.toRingHom
    let h₀ := level_nonzero_field p N hp (reduction p)
    have hi₀ := special_geometricallyIntegral_of_smooth p N hp hN hs
    have H := (field_properties_iff p N hp (reduction p) h₀).mp ⟨hs, hi₀⟩
    let pb := modularJLineFiberMapOfField_isPullback N d h₀ hK
    exact ⟨MorphismProperty.of_isPullback pb H.1, MorphismProperty.of_isPullback pb H.2⟩

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- At an arbitrary good prime, smoothness of the special fibre suffices for good reduction
of the actual arithmetic modular normalization. -/
theorem model_good_of_special_smooth (hN : 4 ≤ N) (hs : Smooth (specialStructure p N hp)) :
    SmoothOfRelativeDimension 1 (modelStructure p N hp) ∧
      IsProper (modelStructure p N hp) ∧ GeometricallyIntegral (modelStructure p N hp) := by
  let X := model p N hp
  let f := modelStructure p N hp
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  obtain ⟨hP, hF⟩ := model_proper_flat p N hp hN
  have : IsProper f := hP
  have : Flat f := hF
  have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  have : LocallyOfFinitePresentation f := inferInstance
  have hS : Smooth f := by
    apply Smooth.of_smooth_fiberToSpecResidueField
    intro x
    let s := (Spec (.of R)).fromSpecResidueField x
    let a := (Spec.preimage s).hom
    have ha : fieldBase p a = s := Spec.map_preimage s
    change Smooth (pullback.snd f s)
    rw [← ha]
    let e := pullbackSymmetry f (fieldBase p a)
    have he : e.hom ≫ fieldFibreStructure p N hp a = pullback.snd f (fieldBase p a) :=
      pullbackSymmetry_hom_comp_fst f (fieldBase p a)
    have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth)
    rw [← he, MorphismProperty.cancel_left_of_respectsIso @Smooth]
    exact (field_properties p N hp hN hs a).1
  have hI : GeometricallyIntegral f := by
    refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
    intro K _ _ Z x s h
    let a := algebraMap R K
    have hG := (field_properties p N hp hN hs a).2
    have : IsIntegral (fieldFibre p N hp a) := GeometricallyIntegral.isIntegral_of_subsingleton
      (fieldFibreStructure p N hp a)
    exact IsIntegral.of_isIso h.flip.isoPullback.inv
  refine ⟨?_, hP, hI⟩
  let η := fieldBase p (algebraMap R ℚ)
  let q := genericStructure N p hp
  let ι := pullback.snd η f
  let _ : (generic N p hp).Over (Spec (.of R)) := ⟨q ≫ η⟩
  have : IsOpenImmersion η := isOpenImmersion_Spec_map_fractionRing R ℚ
  have : IsOpenImmersion ι := inferInstance
  have : ι.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  have : SmoothOfRelativeDimension 1 q := (generic_good N p hp hN).1
  have hη : SmoothOfRelativeDimension 0 η := inferInstance
  have : SmoothOfRelativeDimension 1 (q ≫ η) := by
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) (q ≫ η))
  have hdη : DenseRange η := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    change RingHom.ker (algebraMap R ℚ) ≤ nilradical R
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap R ℚ)).mp (IsFractionRing.injective R ℚ)]
    exact bot_le
  have hd : DenseRange ι := by
    change Dense (Set.range (pullback.snd η f))
    rw [Scheme.Pullback.range_snd]
    exact hdη.preimage f.isOpenMap
  have : Smooth (X ↘ Spec (.of R)) := hS
  have : SmoothOfRelativeDimension 1 ((generic N p hp) ↘ Spec (.of R)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (q ≫ η))
  have : Smooth ((generic N p hp) ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth 1 _
  let E := FiniteLocallyFreeSheaf.relativeDifferentials R X
  let Z := E.rankLocus 1
  have hZ : Set.range ι ⊆ (Z : Set X) := by
    rintro _ ⟨u, rfl⟩
    apply FiniteLocallyFreeSheaf.mem_rankLocus.mpr
    rw [← FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion R ι u]
    exact FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R 1 u
  have hc := Z.isClosed.closure_subset_iff.mpr hZ
  rw [hd.closure_eq] at hc
  exact smoothOfRelativeDimension_of_forall_rank_relativeDifferentials_eq R
    (fun x ↦ FiniteLocallyFreeSheaf.mem_rankLocus.mp (hc (Set.mem_univ x)))

/-- The fine elliptic-curve moduli open in the closed fibre. -/
def specialOpen : geometricCurve N (ZMod p) ⟶ special p N hp :=
  fieldFibreOpen p N hp (reduction p) (level_nonzero_field p N hp (reduction p))

set_option backward.isDefEq.respectTransparency false in
/-- Only points outside the fine moduli open need a separate regularity proof. -/
theorem special_smooth_of_boundary_regular (hN : 4 ≤ N)
    (hReg : ∀ x : special p N hp, x ∉ Set.range (specialOpen p N hp) →
      IsRegularLocalRing ((special p N hp).presheaf.stalk x)) : Smooth (specialStructure p N hp) := by
  let f := specialStructure p N hp
  let i := specialOpen p N hp
  let hK := level_nonzero_field p N hp (reduction p)
  have : IsOpenImmersion i := fieldFibreOpen_isOpenImmersion p N hp (reduction p) hN hK
  have : IsProper f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip (model_proper_flat p N hp hN).1
  have : SmoothOfRelativeDimension 1 (structureMap N (ZMod p)) :=
    MorphismProperty.of_isPullback (isPullback_levelInvertBase N (ZMod p) hK)
      (smoothOfRelativeDimension_one_levelInvertBase N hN)
  have : Smooth (i ≫ f) := by
    change Smooth (fieldFibreOpen p N hp (reduction p) hK ≫ fieldFibreStructure p N hp (reduction p))
    rw [fieldFibreOpen_comp]
    exact SmoothOfRelativeDimension.smooth 1 _
  refine f.smoothLocus_eq_top_iff.mp (top_unique fun x _ ↦ ?_)
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    change y ∈ i ⁻¹ᵁ f.smoothLocus
    rw [i.preimage_smoothLocus_eq f, (i ≫ f).smoothLocus_eq_top]
    trivial
  · have := hReg x hx
    exact f.mem_smoothLocus_of_isRegularLocalRing_stalk

#print axioms special_connected
#print axioms special_geometricallyIntegral_of_smooth
#print axioms model_good_of_special_smooth
#print axioms special_smooth_of_boundary_regular

end
end SectionFive.GoodPrime
