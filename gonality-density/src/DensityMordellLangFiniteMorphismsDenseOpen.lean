import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Shrinking a finite dominant map into prescribed charts

For a finite dominant map of integral schemes, any nonempty open of the
source contains the full preimage of some dense open of the target.
-/

open AlgebraicGeometry CategoryTheory Limits Set

namespace GonalityDensity

universe u

theorem preimage_genericPoint_of_finite_dominant {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    f ⁻¹' {genericPoint Y} = {genericPoint X} := by
  ext x
  change f x = genericPoint Y ↔ x = genericPoint X
  constructor
  · intro hx
    exact ((f.isDiscrete_preimage_singleton (genericPoint Y)).eq_of_specializes
      (genericPoint_specializes x) f.genericPoint_eq_of_isDominant hx).symm
  · intro hx
    rw [hx, f.genericPoint_eq_of_isDominant]

theorem exists_dense_open_preimage_subset_of_finite_dominant {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (U : X.Opens) (hU : (U : Set X).Nonempty) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ f ⁻¹ᵁ V ≤ U := by
  let Z : Set X := (U : Set X)ᶜ
  have hZ : IsClosed (f '' Z) := f.isClosedMap Z U.isOpen.isClosed_compl
  let V : Y.Opens := ⟨(f '' Z)ᶜ, hZ.isOpen_compl⟩
  have hx : genericPoint X ∈ U :=
    (genericPoint_specializes hU.choose).mem_open U.isOpen hU.choose_spec
  have hy : genericPoint Y ∈ V := by
    rintro ⟨x, hxZ, hxy⟩
    have hxf : x ∈ f ⁻¹' {genericPoint Y} := hxy
    rw [preimage_genericPoint_of_finite_dominant f] at hxf
    exact hxZ (hxf ▸ hx)
  refine ⟨V, ?_, fun x hxV => ?_⟩
  · intro y
    apply closure_mono (singleton_subset_iff.mpr hy)
    rw [genericPoint_closure]
    exact mem_univ _
  · by_contra hxU
    exact hxV ⟨x, hxU, rfl⟩

/-- The same shrinking is available when the map is only finite over
a given nonempty open of the target. -/
theorem exists_dense_open_le_preimage_subset_of_finite_on {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (P : Y.Opens) (hP : (P : Set Y).Nonempty) [IsFinite (f ∣_ P)]
    (U : X.Opens) (hU : (U : Set X).Nonempty) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ V ≤ P ∧ f ⁻¹ᵁ V ≤ U := by
  have hGenP : genericPoint Y ∈ P :=
    (genericPoint_specializes hP.choose).mem_open P.isOpen hP.choose_spec
  have hGenX : genericPoint X ∈ f ⁻¹ᵁ P := by
    change f (genericPoint X) ∈ P
    rw [f.genericPoint_eq_of_isDominant]
    exact hGenP
  have hInhabP : Nonempty P := ⟨⟨_, hGenP⟩⟩
  have hInhabX : Nonempty (f ⁻¹ᵁ P) := ⟨⟨_, hGenX⟩⟩
  have hIntP : IsIntegral P.toScheme := isIntegral_of_isOpenImmersion P.ι
  have hIntX : IsIntegral (f ⁻¹ᵁ P).toScheme := isIntegral_of_isOpenImmersion (f ⁻¹ᵁ P).ι
  have hDom : IsDominant (f ∣_ P) := IsDominant.of_isPullback_of_isOpenMap
    (isPullback_morphismRestrict f P).flip P.ι.isOpenEmbedding.isOpenMap
  let U' := (f ⁻¹ᵁ P).ι ⁻¹ᵁ U
  have hU' : (U' : Set (f ⁻¹ᵁ P).toScheme).Nonempty :=
    ⟨⟨genericPoint X, hGenX⟩,
      (genericPoint_specializes hU.choose).mem_open U.isOpen hU.choose_spec⟩
  obtain ⟨V', hDense, hUV⟩ :=
    exists_dense_open_preimage_subset_of_finite_dominant (f ∣_ P) U' hU'
  let V := P.ι ''ᵁ V'
  have hVP : V ≤ P := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hVDense : Dense (V : Set Y) := V.isOpen.dense
    ⟨P.ι hDense.nonempty.choose, hDense.nonempty.choose, hDense.nonempty.choose_spec, rfl⟩
  refine ⟨V, hVDense, hVP, fun x hx => ?_⟩
  let x' : (f ⁻¹ᵁ P).toScheme := ⟨x, hVP hx⟩
  have hx' : (f ∣_ P) x' ∈ P.ι ⁻¹ᵁ V := by
    change (P.ι ((f ∣_ P) x')) ∈ V
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact hx
  have hxV' : (f ∣_ P) x' ∈ V' := by
    rwa [show V = P.ι ''ᵁ V' from rfl, Scheme.Hom.preimage_image_eq] at hx'
  exact hUV hxV'

/-- Pulling back a morphism over an open where its restriction is finite
produces a finite map. -/
theorem finite_pullback_snd_of_range_subset_finite_open {X Y T : Scheme.{u}}
    (f : X ⟶ Y) (P : Y.Opens) [IsFinite (f ∣_ P)] (g : T ⟶ Y)
    (hg : Set.range g ⊆ (P : Set Y)) :
    IsFinite (pullback.snd f g) := by
  have h : Set.range g ⊆ Set.range P.ι := by rwa [Scheme.Opens.range_ι]
  let g₀ := IsOpenImmersion.lift P.ι g h
  have hFac : g₀ ≫ P.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hCart : IsPullback (pullback.snd f g) (pullback.fst f g) (g₀ ≫ P.ι) f :=
    hFac.symm ▸ (IsPullback.of_hasPullback f g).flip
  have hProd := hCart.of_bot' (isPullback_morphismRestrict f P)
  exact MorphismProperty.of_isPullback (P := @IsFinite) hProd.flip inferInstance

end GonalityDensity

#print axioms GonalityDensity.preimage_genericPoint_of_finite_dominant
#print axioms GonalityDensity.exists_dense_open_preimage_subset_of_finite_dominant
#print axioms GonalityDensity.exists_dense_open_le_preimage_subset_of_finite_on
#print axioms GonalityDensity.finite_pullback_snd_of_range_subset_finite_open
