import SectionFiveGoodPrimeModel
import ModularCanonicalThreeTateSection
import Mathlib.RingTheory.Localization.BaseChange

/-! # The rational generic fibre of the good-prime normalization -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry RationalYOneCompactification SporadicIsogenyDescent
open GonalityDensity NajmanSupersingular.YOneModel
open scoped TensorProduct nonZeroDivisors PowerSeries LaurentSeries

namespace SectionFive.GoodPrime

noncomputable section

variable (N : ℕ) [NeZero N]

local notation "B" => PrimeToLevelRing N
private theorem level_rat_nonzero : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

section RationalCanonical

private local instance ratAlgebra : Algebra B ℚ :=
  modularJLineCoefficientAlgebra N ℚ (level_rat_nonzero N)

private local instance : SMul ℤ B := (inferInstance : Algebra ℤ B).toSMul
private local instance : SMul ℤ ℚ := (inferInstance : Algebra ℤ ℚ).toSMul
private local instance : SMul B ℚ := (inferInstance : Algebra B ℚ).toSMul

private local instance : IsScalarTower ℤ B ℚ :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

private local instance : IsFractionRing B ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (N : ℤ)) B ℚ

private theorem toLevelInvertBase_rat :
    toLevelInvertBase N ℚ (level_rat_nonzero N) = Spec.algebraMap B ℚ := by
  unfold toLevelInvertBase Spec.algebraMap
  apply congrArg (fun a : B →+* ℚ ↦ Spec.map (CommRingCat.ofHom a))
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  exact Subsingleton.elim _ _

private theorem canonicalGeneric_normal (hN : 4 ≤ N) :
    IsNormalScheme (modularJLineFiber N ℚ (level_rat_nonzero N)) := by
  have : IsNormalScheme (normalizedModularJLine N) := normalizedModularJLine_normal N hN
  have h := isNormalScheme_pullback_of_forall_tensorProduct (k := B) (K := ℚ)
    (fun A _ _ hA q _ ↦ by
      let S := ℚ ⊗[B] A
      let : Algebra A S := Algebra.TensorProduct.rightAlgebra
      let T := Localization.AtPrime q
      let : Algebra A T := ((algebraMap S T).comp (algebraMap A S)).toAlgebra
      let : SMul A S := (inferInstance : Algebra A S).toSMul
      let : SMul A T := (inferInstance : Algebra A T).toSMul
      let : SMul S T := (inferInstance : Algebra S T).toSMul
      have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq' rfl
      let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors B)
      have : IsLocalization M S := IsLocalization.tensorRight (S := A) ℚ (nonZeroDivisors B)
      let q₀ := q.comap (algebraMap A S)
      have : q₀.IsPrime := Ideal.IsPrime.comap (algebraMap A S)
      have : IsLocalization.AtPrime T q₀ :=
        IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T q
      let e := IsLocalization.algEquiv q₀.primeCompl (Localization.AtPrime q₀) T
      obtain ⟨hd, hI⟩ := hA q₀
      exact ⟨e.symm.toRingEquiv.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.toRingEquiv⟩)
    (modularNormalizationStructure N)
  simpa only [← toLevelInvertBase_rat N] using h

private theorem canonicalGeneric_open_dominant (hN : 4 ≤ N) :
    IsDominant (openToModularJLineFiber N ℚ (level_rat_nonzero N)) := by
  let a := toLevelInvertBase N ℚ (level_rat_nonzero N)
  have : Flat a := by
    rw [show a = Spec.algebraMap B ℚ from toLevelInvertBase_rat N]
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors B)))
  let i := openToModularJLineFiber N ℚ (level_rat_nonzero N)
  have : IsProper (modularJLineFiberStructure N ℚ (level_rat_nonzero N)) :=
    modularJLineFiberStructure_isProper N hN ℚ _
  have : IsOpenImmersion i := openToModularJLineFiber_isOpenImmersion N hN ℚ _
  have : IsLocallyNoetherian (modularJLineFiber N ℚ (level_rat_nonzero N)) :=
    LocallyOfFiniteType.isLocallyNoetherian (modularJLineFiberStructure N ℚ (level_rat_nonzero N))
  have : IsSchemeTheoreticallyDominant i :=
    openToModularJLineFiber_isSchemeTheoreticallyDominant_of_flat N ℚ _
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalGeneric_regularCurve (hN : 4 ≤ N) :
    let X := modularJLineFiber N ℚ (level_rat_nonzero N)
    letI : X.Over (Spec (.of ℚ)) := ⟨modularJLineFiberStructure N ℚ (level_rat_nonzero N)⟩
    X.IsCurveOver ℚ ∧ IsRegular X := by
  let X := modularJLineFiber N ℚ (level_rat_nonzero N)
  let f := modularJLineFiberStructure N ℚ (level_rat_nonzero N)
  let _ : X.Over (Spec (.of ℚ)) := ⟨f⟩
  let i := openToModularJLineFiber N ℚ (level_rat_nonzero N)
  have : IsNormalScheme X := canonicalGeneric_normal N hN
  have : IsProper (X ↘ Spec (.of ℚ)) := modularJLineFiberStructure_isProper N hN ℚ _
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (X ↘ Spec (.of ℚ)))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsOpenImmersion i := openToModularJLineFiber_isOpenImmersion N hN ℚ _
  have : IsDominant i := canonicalGeneric_open_dominant N hN
  let e := productIso N (baseField ℚ)
  have : IsIntegral (rationalYOne N) := SectionFive.rationalOpenIntegral N hN
  have : IsIntegral (geometricCurve N ℚ) := IsIntegral.of_isIso e.inv
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def]
    have hr := ((IrreducibleSpace.isIrreducible_univ _).image i i.continuous.continuousOn).closure
    rwa [Set.image_univ, i.denseRange.closure_eq] at hr
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced _
  have hDim : topologicalKrullDim X = 1 := by
    have : SmoothOfRelativeDimension 1 (structureMap N ℚ) :=
      MorphismProperty.of_isPullback (isPullback_levelInvertBase N ℚ (level_rat_nonzero N))
        (smoothOfRelativeDimension_one_levelInvertBase N hN)
    rw [← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType f i.isOpenEmbedding]
    exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (structureMap N ℚ)
  exact ⟨⟨hDim⟩, IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one hDim.le⟩

end RationalCanonical

variable (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ N)

abbrev generic := fieldFibre p N hp (algebraMap (DVR p) ℚ)

abbrev genericStructure : generic N p hp ⟶ Spec (.of ℚ) :=
  fieldFibreStructure p N hp (algebraMap (DVR p) ℚ)

/-- The rational fine open inside the arithmetic generic fibre. -/
def genericOpen : rationalYOne N ⟶ generic N p hp :=
  (productIso N (baseField ℚ)).inv ≫ fieldFibreOpen p N hp (algebraMap (DVR p) ℚ) (level_rat_nonzero N)

@[reassoc (attr := simp)]
theorem genericOpen_comp : genericOpen N p hp ≫ genericStructure N p hp = rationalStructureMap N := by
  unfold genericOpen genericStructure
  rw [Category.assoc, fieldFibreOpen_comp]
  let e := productIso N (baseField ℚ)
  have h : e.hom ≫ prod.fst = structureMap N ℚ := prod.lift_fst _ _
  rw [← h, Iso.inv_hom_id_assoc]

instance genericOver : (generic N p hp).Over (Spec (.of ℚ)) := ⟨genericStructure N p hp⟩

private abbrev canonicalOpen : rationalYOne N ⟶ modularJLineFiber N ℚ (level_rat_nonzero N) :=
  (productIso N (baseField ℚ)).inv ≫ openToModularJLineFiber N ℚ (level_rat_nonzero N)

private theorem canonicalOpen_comp :
    canonicalOpen N ≫ modularJLineFiberStructure N ℚ (level_rat_nonzero N) = rationalStructureMap N := by
  rw [canonicalOpen, Category.assoc, openToModularJLineFiber_comp]
  let e := productIso N (baseField ℚ)
  have h : e.hom ≫ prod.fst = structureMap N ℚ := prod.lift_fst _ _
  rw [← h, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The arithmetic generic fibre is the Section 5 curve, also at odd levels. -/
theorem exists_curveIso (hN : 4 ≤ N) :
    ∃ e : SectionFive.curve N hN ≅ generic N p hp,
      SectionFive.inclusion N hN ≫ e.hom = genericOpen N p hp ∧
      e.hom ≫ genericStructure N p hp = SectionFive.curve N hN ↘ Spec (.of ℚ) := by
  let Y := modularJLineFiber N ℚ (level_rat_nonzero N)
  let f := modularJLineFiberStructure N ℚ (level_rat_nonzero N)
  let _ : Y.Over (Spec (.of ℚ)) := ⟨f⟩
  have : Y.IsCurveOver ℚ := (canonicalGeneric_regularCurve N hN).1
  have : IsRegular Y := (canonicalGeneric_regularCurve N hN).2
  have := openToModularJLineFiber_isOpenImmersion N hN ℚ (level_rat_nonzero N)
  have : IsOpenImmersion (canonicalOpen N) := by unfold canonicalOpen; infer_instance
  let := SectionFive.rationalOpenIntegral N hN
  let e := normalizedCurveIsoOfOpen N hN (canonicalOpen N) (canonicalOpen_comp N)
  let b := fieldFibreIso p N hp (algebraMap (DVR p) ℚ) (level_rat_nonzero N)
  have he : e.hom.IsOver (Spec (.of ℚ)) := by dsimp [e, normalizedCurveIsoOfOpen]; infer_instance
  refine ⟨e ≪≫ b.symm, ?_, ?_⟩
  · change SectionFive.inclusion N hN ≫ e.hom ≫ b.inv = genericOpen N p hp
    rw [← Category.assoc, openToNormalizedCurve_comp_isoOfOpen N hN (canonicalOpen N) (canonicalOpen_comp N)]
    exact Category.assoc _ _ _
  · change e.hom ≫ b.inv ≫ genericStructure N p hp = _
    unfold genericStructure
    rw [← fieldFibreIso_comp p N hp (algebraMap (DVR p) ℚ) (level_rat_nonzero N), Iso.inv_hom_id_assoc]
    exact HomIsOver.comp_over

private theorem generic_isProper (hN : 4 ≤ N) : IsProper (genericStructure N p hp) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip (model_proper_flat p N hp hN).1

/-- Density bounds on the rational arithmetic fibre give the Section 5 density bound. -/
theorem densityBound_curve_iff (hN : 4 ≤ N) (a c : ℕ) :
    SporadicLifts.DensityBound (SectionFive.curve N hN ↘ Spec (.of ℚ)) a c ↔
      SporadicLifts.DensityBound (genericStructure N p hp) a c := by
  obtain ⟨e, _, he⟩ := exists_curveIso N p hp hN
  let f := genericStructure N p hp
  have : IsProper f := generic_isProper N p hp hN
  have := LocallyOfFiniteType.jacobsonSpace f
  have hr : Set.range e.hom = Set.univ := Set.range_eq_univ.mpr e.hom.homeomorph.surjective
  have hb : (Set.range e.hom)ᶜ.Finite := by simp [hr]
  simpa only [f, he] using SporadicCompactification.densityBound_openImmersion_iff f e.hom hb a c

private abbrev LaurentRat := ℚ⸨X⸩
private abbrev FormalRat := ℚ⟦X⟧

set_option backward.isDefEq.respectTransparency false in
/-- The Laurent Tate marking extends at zero to a rational point of the proper fibre. -/
theorem exists_generic_section (hN : 4 ≤ N) :
    ∃ a : Spec (.of ℚ) ⟶ generic N p hp, a ≫ genericStructure N p hp = 𝟙 _ := by
  let c := genericStructure N p hp
  have : IsProper c := generic_isProper N p hp hN
  let s := Spec.algebraMap ℚ FormalRat
  let sη := Spec.algebraMap FormalRat LaurentRat
  let s₀ := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : FormalRat →+* ℚ))
  obtain ⟨f⟩ := exists_tateLaurent_yOne_point N hN
  let f₀ : Spec (.of LaurentRat) ⟶ rationalYOne N := prod.lift (sη ≫ s) f
  let fη := f₀ ≫ genericOpen N p hp
  have hfη : fη ≫ c = sη ≫ s := by
    change (f₀ ≫ genericOpen N p hp) ≫ genericStructure N p hp = _
    rw [Category.assoc, genericOpen_comp]
    exact prod.lift_fst _ _
  let b := pullback.lift sη fη hfη.symm
  have hb : b ≫ pullback.fst s c = sη := pullback.lift_fst _ _ _
  obtain ⟨g, ⟨_, hg⟩, _⟩ := existsUnique_section_extension_over_dvr (pullback.fst s c) b hb
  refine ⟨s₀ ≫ g ≫ pullback.snd s c, ?_⟩
  change s₀ ≫ g ≫ pullback.snd s c ≫ c = _
  rw [← pullback.condition, ← Category.assoc g, hg, Category.id_comp]
  change Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : FormalRat →+* ℚ)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ FormalRat)) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hε : (PowerSeries.constantCoeff : FormalRat →+* ℚ).comp (algebraMap ℚ FormalRat) = RingHom.id ℚ :=
    RingHom.ext PowerSeries.constantCoeff_C
  rw [hε]
  exact Spec.map_id _

set_option backward.isDefEq.respectTransparency false in
/-- The arithmetic normalization has a section over `ℤ_(p)` at all good levels. -/
theorem exists_model_section (hN : 4 ≤ N) :
    ∃ a : Spec (.of (DVR p)) ⟶ model p N hp, a ≫ modelStructure p N hp = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_generic_section N p hp hN
  let f := modelStructure p N hp
  let η := fieldBase p (algebraMap (DVR p) ℚ)
  let b := a ≫ pullback.snd η f
  have : IsProper f := (model_proper_flat p N hp hN).1
  have hb : b ≫ f = η := by
    change a ≫ pullback.snd η f ≫ f = _
    rw [← pullback.condition, ← Category.assoc, ha, Category.id_comp]
  obtain ⟨x, ⟨_, hx⟩, _⟩ := existsUnique_section_extension_over_dvr f b hb
  exact ⟨x, hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- The rational fibre has good curve properties regardless of the parity of the level. -/
theorem generic_good (hN : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (genericStructure N p hp) ∧
      IsProper (genericStructure N p hp) ∧ GeometricallyIntegral (genericStructure N p hp) := by
  let Y := modularJLineFiber N ℚ (level_rat_nonzero N)
  let f := modularJLineFiberStructure N ℚ (level_rat_nonzero N)
  let _ : Y.Over (Spec (.of ℚ)) := ⟨f⟩
  have : Y.IsCurveOver ℚ := (canonicalGeneric_regularCurve N hN).1
  have : IsRegular Y := (canonicalGeneric_regularCurve N hN).2
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (Y ↘ Spec (.of ℚ)))
  have : Smooth f := f.smooth_of_isRegularLocalRing_stalk
  have hs : SmoothOfRelativeDimension 1 f :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq f (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ)
  let e := fieldFibreIso p N hp (algebraMap (DVR p) ℚ) (level_rat_nonzero N)
  have hq : SmoothOfRelativeDimension 1 (genericStructure N p hp) := by
    unfold genericStructure
    rw [← fieldFibreIso_comp p N hp (algebraMap (DVR p) ℚ) (level_rat_nonzero N)]
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) e.hom f).mpr hs
  have : ConnectedSpace (generic N p hp) := e.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  have : Smooth (genericStructure N p hp) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨a, ha⟩ := exists_generic_section N p hp hN
  exact ⟨hq, generic_isProper N p hp hN, Smooth.geometricallyIntegral_of_section ha⟩

#print axioms exists_curveIso
#print axioms densityBound_curve_iff
#print axioms exists_generic_section
#print axioms exists_model_section
#print axioms generic_good

end
end SectionFive.GoodPrime
