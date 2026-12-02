import DensityCubeRestrictionCone

/-! # A neighbourhood with a section from the two-face cohomology test -/

open CategoryTheory Limits
open CochainComplex CategoryTheory.Pretriangulated

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard

section Field

variable {k : Type u} [Field k] {K L : CochainComplex (ModuleCat.{u} k) ℤ} (φ : K ⟶ L)

private theorem mono_derivedCohomologyMap_of_mono (i : ℤ)
    (h : Mono (HomologicalComplex.homologyMap φ i)) :
    Mono ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).map (DerivedCategory.Q.map φ)) := by
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} k) i
  have hw := e.hom.naturality φ
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).map (DerivedCategory.Q.map φ) ≫ e.hom.app L =
    e.hom.app K ≫ HomologicalComplex.homologyMap φ i at hw
  have : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).map (DerivedCategory.Q.map φ) ≫ e.hom.app L) :=
    hw ▸ inferInstanceAs (Mono (e.hom.app K ≫ HomologicalComplex.homologyMap φ i))
  exact mono_of_mono _ (e.hom.app L)

/-- The dimension of cohomology of the target is bounded by the sum of the dimensions of
cohomology of the source and of the cone. -/
theorem finrank_homology_target_le_source_add_cone (i : ℤ)
    [Module.Finite k (K.homology i)] [Module.Finite k (L.homology i)]
    [Module.Finite k ((mappingCone φ).homology i)] :
    Module.finrank k (L.homology i) ≤
      Module.finrank k (K.homology i) + Module.finrank k ((mappingCone φ).homology i) := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle φ)
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} k) i
  let e₁ := (e.app K).toLinearEquiv
  have : Module.Finite k ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) i).obj K) :=
    inferInstanceAs (Module.Finite k (K.homology i))
  let e₂ := (e.app L).toLinearEquiv
  have : Module.Finite k ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) i).obj L) :=
    inferInstanceAs (Module.Finite k (L.homology i))
  let e₃ := (e.app (mappingCone φ)).toLinearEquiv
  have : Module.Finite k ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) i).obj (mappingCone φ)) :=
    inferInstanceAs (Module.Finite k ((mappingCone φ).homology i))
  have : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj T.obj₁) :=
    Module.Finite.equiv e₁.symm
  have : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj T.obj₂) :=
    Module.Finite.equiv e₂.symm
  have : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj T.obj₃) :=
    Module.Finite.equiv e₃.symm
  exact e₂.finrank_eq ▸ e₁.finrank_eq ▸ e₃.finrank_eq ▸
    finrank_triangle_obj₂_le_add T (DerivedCategory.mappingCone_triangle_distinguished φ) i

/-- Injectivity in two consecutive degrees makes the cohomology of the cone the corresponding
cokernel on cohomology. -/
theorem finrank_homology_target_eq_source_add_cone_of_mono (i : ℤ)
    [Module.Finite k (L.homology i)]
    (h₀ : Mono (HomologicalComplex.homologyMap φ i))
    (h₁ : Mono (HomologicalComplex.homologyMap φ (i + 1))) :
    Module.finrank k (L.homology i) =
      Module.finrank k (K.homology i) + Module.finrank k ((mappingCone φ).homology i) := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle φ)
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} k) i
  let e₁ := (e.app K).toLinearEquiv
  let e₂ := (e.app L).toLinearEquiv
  have : Module.Finite k ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) i).obj L) :=
    inferInstanceAs (Module.Finite k (L.homology i))
  let e₃ := (e.app (mappingCone φ)).toLinearEquiv
  have : Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj T.obj₂) :=
    Module.Finite.equiv e₂.symm
  exact e₂.finrank_eq ▸ e₁.finrank_eq ▸ e₃.finrank_eq ▸
    finrank_triangle_obj₂_eq_add_of_mono T (DerivedCategory.mappingCone_triangle_distinguished φ) i
      (mono_derivedCohomologyMap_of_mono φ i h₀) (mono_derivedCohomologyMap_of_mono φ (i + 1) h₁)

end Field

section Base

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L)

local notation "F" p => (ModuleCat.extendScalars (algebraMap R (PrimeSpectrum.asIdeal p).ResidueField)).mapHomologicalComplex (.up ℤ)
local notation "Kb" p => (F p).obj K
local notation "Lb" p => (F p).obj L
local notation "φb" p => (F p).map φ

private theorem finite_homology_baseChange_of_bounded_flat
    (C : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [C.IsStrictlyGE a] [C.IsStrictlyLE b]
    (hFlat : ∀ i, Module.Flat R (C.X i)) (hC : ∀ i, Module.Finite R (C.homology i)) (i : ℤ)
    (p : PrimeSpectrum R) :
    Module.Finite p.asIdeal.ResidueField (((F p).obj C).homology i) := by
  obtain ⟨P, ψ, _, _, hP, _, hψ⟩ := exists_quasiIso_finite_projective C a b hFlat hC
  let κ := p.asIdeal.ResidueField
  have : Module.Finite R (P.X i) := (hP i).1
  have : Module.Finite κ (((F p).obj P).X i) := by
    change Module.Finite κ ((ModuleCat.extendScalars (algebraMap R κ)).obj (P.X i))
    infer_instance
  have : Module.Finite κ (((F p).obj P).cycles i) :=
    Module.Finite.of_injective (((F p).obj P).iCycles i).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite κ (((F p).obj P).homology i) :=
    Module.Finite.of_surjective (((F p).obj P).homologyπ i).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have : QuasiIso ((F p).map ψ) := hψ κ (algebraMap R κ)
  exact Module.Finite.equiv ((asIso (HomologicalComplex.homologyMap ((F p).map ψ) i)).toLinearEquiv)

set_option maxHeartbeats 1600000 in
/-- Suppose the two face complexes have total degree-zero cohomology dimension two on every
fibre. At a fibre with a unique ambient section, injectivity on cohomology in degrees zero
and one gives an open neighbourhood throughout which an ambient section exists. -/
theorem exists_open_nonzero_homology_of_twoFace_test (a b : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE a] [K.IsStrictlyLE b] [L.IsStrictlyLE b]
    (hFlatK : ∀ i, Module.Flat R (K.X i)) (hFlatL : ∀ i, Module.Flat R (L.X i))
    (hK : ∀ i, Module.Finite R (K.homology i)) (hL : ∀ i, Module.Finite R (L.homology i))
    (p : PrimeSpectrum R)
    (hTwo : ∀ q : PrimeSpectrum R, Module.finrank q.asIdeal.ResidueField ((Lb q).homology 0) = 2)
    (hOne : Module.finrank p.asIdeal.ResidueField ((Kb p).homology 0) = 1)
    (hInj₀ : Mono (HomologicalComplex.homologyMap (φb p) 0))
    (hInj₁ : Mono (HomologicalComplex.homologyMap (φb p) 1)) :
    ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, 0 < Module.finrank q.asIdeal.ResidueField ((Kb q).homology 0) := by
  let coneDim (q : PrimeSpectrum R) :=
    Module.finrank q.asIdeal.ResidueField ((mappingCone (φb q)).homology 0)
  have hu : UpperSemicontinuous coneDim :=
    upperSemicontinuous_finrank_homology_restrictionCone φ a b hFlatK hFlatL hK hL 0
  have hKf (q : PrimeSpectrum R) (i : ℤ) :
      Module.Finite q.asIdeal.ResidueField ((Kb q).homology i) :=
    finite_homology_baseChange_of_bounded_flat K a b hFlatK hK i q
  have hLf (q : PrimeSpectrum R) (i : ℤ) :
      Module.Finite q.asIdeal.ResidueField ((Lb q).homology i) :=
    finite_homology_baseChange_of_bounded_flat L a b hFlatL hL i q
  have hCtr : coneDim p = 1 := by
    have := hLf p 0
    have hh := finrank_homology_target_eq_source_add_cone_of_mono (φb p) 0 hInj₀ hInj₁
    rw [hTwo p, hOne] at hh
    change 2 = 1 + coneDim p at hh
    omega
  refine ⟨coneDim ⁻¹' Set.Iio 2, (upperSemicontinuous_iff_isOpen_preimage.mp hu) 2, ?_, ?_⟩
  · change coneDim p < 2
    omega
  · intro q hq
    have := hKf q 0
    have := hLf q 0
    have := finite_homology_restrictionCone (φb q) (hKf q) (hLf q) 0
    have hh := finrank_homology_target_le_source_add_cone (φb q) 0
    rw [hTwo q] at hh
    change coneDim q < 2 at hq
    change 2 ≤ Module.finrank q.asIdeal.ResidueField ((Kb q).homology 0) + coneDim q at hh
    omega

end Base

#print axioms finrank_homology_target_le_source_add_cone
#print axioms finrank_homology_target_eq_source_add_cone_of_mono
#print axioms exists_open_nonzero_homology_of_twoFace_test

end
end GonalityDensity
