import IgusaProperStepComparison
import IgusaFullLevelUniversalNormalizationFibre
import IgusaComponentPlaceAdapter

/-! # Local charts of proper normalizations at regular interior points -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section Lift

variable {K : Type u} [Field K] [PerfectField K] {X : Scheme.{u}} [IsIntegral X]
  (m : X ⟶ Spec (.of K)) [LocallyOfFiniteType m]
  {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (j : Spec (.of R) ⟶ X) [IsDominant j] [IsPreimmersion j]

private abbrev ν : (genericInclusion X).normalization ⟶ X :=
  (genericInclusion X).fromNormalization

include m in
/-- A DVR chart at an interior point lifts uniquely to the normalization. Its
lift is still a dominant preimmersion. -/
theorem lift_to_affineNormalization :
    ∃ l : Spec (.of R) ⟶ (genericInclusion X).normalization,
      l ≫ ν = j ∧ IsDominant l ∧ IsPreimmersion l ∧
        ∀ {D : Scheme.{u}} (φ : D ⟶ Spec (.of R))
          (l' : D ⟶ (genericInclusion X).normalization),
          l' ≫ ν = φ ≫ j → l' = φ ≫ l := by
  let n := ν (X := X)
  have := IgusaDifferentPlace.stalk_isDiscreteValuationRing_of_localModel j
  have : IsRegularLocalRing (X.presheaf.stalk (j (closedPoint R))) := inferInstance
  obtain ⟨U, _, hxU, hIso⟩ := normalization_isIso_near_regular m (j (closedPoint R))
  let v : Spec (.of R) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι j (by
      rintro _ ⟨s, rfl⟩
      have hs := ((IsLocalRing.specializes_closedPoint s).map j.continuous).mem_open U.isOpen hxU
      exact ⟨⟨j s, hs⟩, rfl⟩)
  have hv : v ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  let l := (v ≫ inv (n ∣_ U)) ≫ (n ⁻¹ᵁ U).ι
  have hl : l ≫ n = j := by
    change ((v ≫ inv (n ∣_ U)) ≫ (n ⁻¹ᵁ U).ι) ≫ n = j
    rw [Category.assoc, ← morphismRestrict_ι, Category.assoc, IsIso.inv_hom_id_assoc, hv]
  have : IsDominant (v ≫ U.ι) := hv.symm ▸ inferInstanceAs (IsDominant j)
  have : IsDominant v := IsDominant.of_comp_of_isOpenImmersion v U.ι
  have : IsPreimmersion (v ≫ U.ι) := hv.symm ▸ inferInstanceAs (IsPreimmersion j)
  have : IsPreimmersion v := IsPreimmersion.of_comp v U.ι
  have : Nonempty (n ⁻¹ᵁ U).toScheme := ⟨inv (n ∣_ U) (v (closedPoint R))⟩
  have : IsDominant (n ⁻¹ᵁ U).ι := isDominant_of_isOpenImmersion _
  refine ⟨l, hl, inferInstanceAs (IsDominant ((v ≫ inv (n ∣_ U)) ≫ (n ⁻¹ᵁ U).ι)),
    inferInstanceAs (IsPreimmersion ((v ≫ inv (n ∣_ U)) ≫ (n ⁻¹ᵁ U).ι)), ?_⟩
  intro D φ l' h'
  let H := isPullback_morphismRestrict n U
  let k := H.lift (φ ≫ v) l' (by rw [Category.assoc, hv, h'])
  have hk : k ≫ n ∣_ U = φ ≫ v := H.lift_fst _ _ _
  have hk' : k ≫ (n ⁻¹ᵁ U).ι = l' := H.lift_snd _ _ _
  have he : k = φ ≫ v ≫ inv (n ∣_ U) := by
    apply (cancel_mono (n ∣_ U)).mp
    simp only [hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← hk', he]
  change (φ ≫ v ≫ inv (n ∣_ U)) ≫ (n ⁻¹ᵁ U).ι = φ ≫ ((v ≫ inv (n ∣_ U)) ≫ (n ⁻¹ᵁ U).ι)
  simp only [Category.assoc]

end Lift

section Proper

open IgusaComponentPlace IgusaDifferentPlace IgusaChartAction

variable {K : Type u} [Field K] [IsAlgClosed K] {A B S Y : Scheme.{u}}
  [IsIntegral A] [IsIntegral B] [QuasiSeparatedSpace Y]
  (f : A ⟶ S) (g : B ⟶ S) (j : S ⟶ Y)
  (t : A ⟶ B) [IsDominant t] (ht : t ≫ g = f)
  [IsFinite f] [IsFinite g] [IsFinite t] [IsOpenImmersion j]
  (mA : A ⟶ Spec (.of K)) [LocallyOfFiniteType mA]
  (mB : B ⟶ Spec (.of K)) [LocallyOfFiniteType mB]
  {R T : CommRingCat.{u}} (lB : Spec R ⟶ B) [IsDominant lB] [IsPreimmersion lB]
  (lA : Spec T ⟶ A) [IsDominant lA] [IsPreimmersion lA]
  (q : R ⟶ T) (hq : lA ≫ t = Spec.map q ≫ lB)

local notation "ZA" => coverNormalization f j
local notation "ZB" => coverNormalization g j
local notation "s" => coverNormalizationMapOf f g j t ht

variable [IsDomain R] [IsDomain T] [IsDiscreteValuationRing R] [IsDiscreteValuationRing T]

include mA mB hq in
/-- The two local DVR charts lift to compatible charts of the proper normalizations.
Their projections to the base are the original chart projections. -/
theorem coverNormalizationMapOf_compatible_charts :
    ∃ (iA : Spec T ⟶ ZA) (iB : Spec R ⟶ ZB),
      IsDominant iA ∧ IsDominant iB ∧ IsPreimmersion iA ∧ IsPreimmersion iB ∧
      iA ≫ coverNormalizationMap f j = lA ≫ f ≫ j ∧
      iB ≫ coverNormalizationMap g j = lB ≫ g ≫ j ∧
      iA ≫ s = Spec.map q ≫ iB := by
  obtain ⟨kA, hkA, _, _, _⟩ := lift_to_affineNormalization mA lA
  obtain ⟨kB, hkB, _, _, hkBu⟩ := lift_to_affineNormalization mB lB
  let eA := coverNormalizationInterior f j
  let eB := coverNormalizationInterior g j
  have : IsDominant eA := isDominant_of_isOpenImmersion eA
  have : IsDominant eB := isDominant_of_isOpenImmersion eB
  let iA := kA ≫ eA
  let iB := kB ≫ eB
  have hA : iA ≫ coverNormalizationMap f j = lA ≫ f ≫ j := by
    calc
      _ = kA ≫ ((genericInclusion A).fromNormalization ≫ f) ≫ j :=
        (Category.assoc _ _ _).trans (congrArg (kA ≫ ·) (coverNormalizationInterior_isPullback f j).w)
      _ = _ := by
        rw [Category.assoc, ← Category.assoc kA, hkA]
  have hB : iB ≫ coverNormalizationMap g j = lB ≫ g ≫ j := by
    calc
      _ = kB ≫ ((genericInclusion B).fromNormalization ≫ g) ≫ j :=
        (Category.assoc _ _ _).trans (congrArg (kB ≫ ·) (coverNormalizationInterior_isPullback g j).w)
      _ = _ := by
        rw [Category.assoc, ← Category.assoc kB, hkB]
  have hstep : kA ≫ affineNormalizationStep t = Spec.map q ≫ kB := by
    apply hkBu (Spec.map q)
    rw [Category.assoc, affineNormalizationStep_comp, ← Category.assoc, hkA, hq]
  have hs : iA ≫ s = Spec.map q ≫ iB := by
    dsimp only [iA, iB]
    rw [Category.assoc, coverNormalizationInterior_natural f g j t ht, ← Category.assoc, hstep,
      Category.assoc]
  exact ⟨iA, iB, inferInstance, inferInstance, inferInstance, inferInstance,
    hA, hB, hs⟩

end Proper

#print axioms lift_to_affineNormalization
#print axioms coverNormalizationMapOf_compatible_charts

end

end IgusaFullLevelUniversal
