import DensityMordellLangSteinGroup
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.RingTheory.Etale.Reduced
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Relative normalization of a smooth proper scheme over a field

The connected case identifies the relative normalization with the spectrum
of the finite field of global functions, including geometric connectedness
of the first map.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A morphism with constants as its global functions over a field has
geometrically connected fibres, provided its source is quasi-compact and
quasi-separated. -/
theorem geometricallyConnected_of_isIso_appTop_of_field {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [CompactSpace X] [QuasiSeparatedSpace X]
    [IsIso f.appTop] : GeometricallyConnected f := by
  constructor
  intro L _ y Y p q h
  have hY : Flat y := by
    let _ : (Spec (.of L)).Over (Spec (.of K)) := ⟨y⟩
    exact inferInstanceAs (Flat ((Spec (.of L)) ↘ Spec (.of K)))
  have hIso : IsIso q.appTop := isIso_appTop_of_isPullback_of_flat h
  let e := (Scheme.ΓSpecIso (.of L)).symm ≪≫ asIso q.appTop
  let _ : Field Γ(Y, ⊤) := (e.symm.commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField L)).toField
  exact Y.connectedSpace_of_isLocalRing_Γ

set_option backward.isDefEq.respectTransparency false in
/-- Over an affine base, a universally closed quasi-separated morphism has
relative normalization equal to the spectrum of global sections. -/
noncomputable def normalizationIsoSpecΓ_of_universallyClosed
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] [UniversallyClosed f] [QuasiSeparated f] :
    f.normalization ≅ Spec Γ(X, ⊤) := by
  let r := Spec.map f.appTop ≫ Y.isoSpec.inv
  have hF : X.toSpecΓ ≫ r = f := Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv f
  have hInt : IsIntegralHom (Spec.map f.appTop) :=
    IsIntegralHom.SpecMap_iff.mpr (isIntegral_appTop_of_universallyClosed f)
  have hR : IsIntegralHom r := inferInstanceAs (IsIntegralHom (Spec.map f.appTop ≫ Y.isoSpec.inv))
  have hN : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  let m := f.normalizationDesc X.toSpecΓ r hF.symm
  let n := Spec.map f.toNormalization.appTop ≫ f.normalization.isoSpec.inv
  have hm : f.toNormalization ≫ m = X.toSpecΓ := f.toNormalization_normalizationDesc _ _ _
  have hmb : m ≫ r = f.fromNormalization := f.normalizationDesc_comp _ _ _
  have hn : X.toSpecΓ ≫ n = f.toNormalization :=
    Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv f.toNormalization
  have hnb : n ≫ f.fromNormalization = r := by
    apply X.toSpecΓ.eq_of_comp_eq_of_mono_appTop
    rw [← Category.assoc, hn, f.toNormalization_fromNormalization, hF]
  refine ⟨m, n, ?_, ?_⟩
  · apply Scheme.Hom.normalization.hom_ext f (m ≫ n) (𝟙 _) f.fromNormalization
    · rw [← Category.assoc, hm, hn, Category.comp_id]
    · rw [Category.assoc, hnb, hmb]
    · exact Category.id_comp _
  · apply X.toSpecΓ.eq_of_comp_eq_of_mono_appTop
    rw [← Category.assoc, hn, hm, Category.comp_id]

@[reassoc]
theorem toNormalization_normalizationIsoSpecΓ_of_universallyClosed_hom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] [UniversallyClosed f] [QuasiSeparated f] :
    f.toNormalization ≫ (normalizationIsoSpecΓ_of_universallyClosed f).hom = X.toSpecΓ := by
  simp only [normalizationIsoSpecΓ_of_universallyClosed, Scheme.Hom.toNormalization_normalizationDesc]

@[reassoc]
theorem normalizationIsoSpecΓ_of_universallyClosed_hom_comp
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] [UniversallyClosed f] [QuasiSeparated f] :
    (normalizationIsoSpecΓ_of_universallyClosed f).hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv =
      f.fromNormalization := by
  simp only [normalizationIsoSpecΓ_of_universallyClosed, Scheme.Hom.normalizationDesc_comp]

/-- The ground-field map into the global functions of a scheme over its spectrum. -/
abbrev fieldGlobalSectionsMap {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) : CommRingCat.of K ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop

set_option backward.isDefEq.respectTransparency false in
/-- A smooth proper scheme, including the disconnected case, has a finite
algebra of global sections. Restriction to its finitely many connected
components embeds its global sections in a finite product of finite algebras. -/
theorem finite_fieldGlobalSectionsMap_of_smooth_proper {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsProper f] [Smooth f] :
    (fieldGlobalSectionsMap f).hom.Finite := by
  let P := fieldGlobalSectionsMap f
  let _ : Algebra K Γ(X, ⊤) := P.hom.toAlgebra
  have hNoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hCompact : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hN : IsNoetherian X := ⟨⟩
  let I := ConnectedComponents X
  let V (a : I) : X.Opens := a.opens
  let ρ (a : I) := (V a).ι.appTop.hom
  let a (i : I) := (ρ i).comp P.hom
  let _ (i : I) : Algebra K Γ((V i).toScheme, ⊤) := (a i).toAlgebra
  have hFin (i : I) : Module.Finite K Γ((V i).toScheme, ⊤) := by
    let g := (V i).ι ≫ f
    have hProper : IsProper g := inferInstanceAs (IsProper ((V i).ι ≫ f))
    have hSmooth : Smooth g := inferInstanceAs (Smooth ((V i).ι ≫ f))
    have hIrr : IrreducibleSpace (V i).toScheme := Smooth.irreducibleSpace_of_connectedSpace g
    have hRed : IsReduced (V i).toScheme := g.isReduced_of_smooth
    have hInt : IsIntegral (V i).toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    apply RingHom.finite_algebraMap.mp
    change (a i).Finite
    have hRing : a i = (fieldGlobalSectionsMap g).hom := by
      rw [show fieldGlobalSectionsMap g =
          (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ (V i).ι.appTop by
            simp only [fieldGlobalSectionsMap, g, Scheme.Hom.comp_appTop]]
      ext x
      rfl
    rw [hRing]
    exact (finite_appTop_of_universallyClosed K g).comp
      (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective)
  let Q : Γ(X, ⊤) →ₐ[K] (∀ i : I, Γ((V i).toScheme, ⊤)) :=
    { toFun := fun s i ↦ ρ i s
      map_one' := funext fun i ↦ map_one (ρ i)
      map_mul' := fun s t ↦ funext fun i ↦ map_mul (ρ i) s t
      map_zero' := funext fun i ↦ map_zero (ρ i)
      map_add' := fun s t ↦ funext fun i ↦ map_add (ρ i) s t
      commutes' := fun _ ↦ rfl }
  have hCov : (⊤ : X.Opens) ≤ ⨆ i : I, V i := by
    intro x _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨ConnectedComponents.mk x, ?_⟩
    exact ConnectedComponents.mem_opens.mpr rfl
  have hInjective : Function.Injective Q := by
    intro s t h
    apply X.sheaf.eq_of_locally_eq' V ⊤ (fun _ ↦ homOfLE le_top) hCov
    intro i
    have hApp := (V i).ι.app_appIso_inv ⊤
    have he : ρ i s = ρ i t := congrFun h i
    change (X.presheaf.map (homOfLE le_top).op).hom s =
      (X.presheaf.map (homOfLE le_top).op).hom t
    have he' := congrArg ((V i).ι.appIso ((V i).ι ⁻¹ᵁ ⊤)).inv he
    change ((V i).ι.app ⊤ ≫ ((V i).ι.appIso ((V i).ι ⁻¹ᵁ ⊤)).inv).hom s =
      ((V i).ι.app ⊤ ≫ ((V i).ι.appIso ((V i).ι ⁻¹ᵁ ⊤)).inv).hom t at he'
    rw [hApp] at he'
    have hV : (V i).ι ''ᵁ ((V i).ι ⁻¹ᵁ (⊤ : X.Opens)) = V i := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_top_eq, Scheme.Opens.opensRange_ι]
    have hTransport (W : X.Opens) (hW : W = V i)
        (h : (X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom s =
          (X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom t) :
        (X.presheaf.map (homOfLE (show V i ≤ ⊤ from le_top)).op).hom s =
          (X.presheaf.map (homOfLE (show V i ≤ ⊤ from le_top)).op).hom t := by
      subst W
      exact h
    exact hTransport _ hV he'
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_injective Q.toLinearMap hInjective)

set_option backward.isDefEq.respectTransparency false in
/-- The affinization morphism of a quasi-compact, quasi-separated scheme
with reduced Artinian global functions has geometrically connected fibres. -/
theorem geometricallyConnected_toSpecΓ_of_isArtinian {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] [IsArtinianRing Γ(X, ⊤)]
    [_root_.IsReduced Γ(X, ⊤)] : GeometricallyConnected X.toSpecΓ := by
  constructor
  intro L _ y Y p q h
  obtain ⟨a, rfl⟩ : ∃ a, Spec.map a = y := ⟨_, Spec.map_preimage y⟩
  let _ : Algebra Γ(X, ⊤) L := a.hom.toAlgebra
  have : IsSemisimpleRing Γ(X, ⊤) := IsArtinianRing.isSemisimpleRing_of_isReduced _
  have hProj : Module.Projective Γ(X, ⊤) L := Module.projective_of_isSemisimpleRing _ _
  have hF : Flat (Spec.map a) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hIso : IsIso q.appTop := isIso_appTop_of_isPullback_of_flat h
  let e := (Scheme.ΓSpecIso (.of L)).symm ≪≫ asIso q.appTop
  let _ : Field Γ(Y, ⊤) := (e.symm.commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField L)).toField
  exact Y.connectedSpace_of_isLocalRing_Γ

set_option backward.isDefEq.respectTransparency false in
/-- The canonical normalization factorization of a smooth proper scheme over
a perfect field has a geometrically connected first map and finite étale
second map, even when the source is disconnected. -/
theorem normalization_factors_of_smooth_proper_over_field {K : Type u} [Field K] [PerfectField K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [Smooth f] [IsProper f] :
    GeometricallyConnected f.toNormalization ∧ IsFinite f.fromNormalization ∧
      Etale f.fromNormalization := by
  let a := fieldGlobalSectionsMap f
  let _ : Algebra K Γ(X, ⊤) := a.hom.toAlgebra
  have hFinite : a.hom.Finite := finite_fieldGlobalSectionsMap_of_smooth_proper f
  have hFiniteAlg : Module.Finite K Γ(X, ⊤) := RingHom.finite_algebraMap.mp hFinite
  have hArt : IsArtinianRing Γ(X, ⊤) := IsArtinianRing.of_finite K _
  have hXRed : IsReduced X := f.isReduced_of_smooth
  have hRed : _root_.IsReduced Γ(X, ⊤) := IsReduced.component_reduced ⊤
  have hA : Algebra.Etale K Γ(X, ⊤) := algebraEtale_iff_finite_and_isReduced.mpr ⟨hFiniteAlg, hRed⟩
  have hSpecF : IsFinite (Spec.map a) := (IsFinite.SpecMap_iff _).mpr hFinite
  have hSpecE : Etale (Spec.map a) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hA)
  have hC : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hQ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have hConn : GeometricallyConnected X.toSpecΓ := geometricallyConnected_toSpecΓ_of_isArtinian
  let e := normalizationIsoSpecΓ_of_universallyClosed f
  have hTo : f.toNormalization ≫ e.hom = X.toSpecΓ :=
    toNormalization_normalizationIsoSpecΓ_of_universallyClosed_hom f
  have hFrom : e.hom ≫ Spec.map a = f.fromNormalization := by
    rw [show Spec.map a = Spec.map f.appTop ≫ (Spec (.of K)).isoSpec.inv by
      apply X.toSpecΓ.eq_of_comp_eq_of_mono_appTop
      rw [Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv]
      simp only [a, fieldGlobalSectionsMap, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]]
    exact normalizationIsoSpecΓ_of_universallyClosed_hom_comp f
  have hConn' : GeometricallyConnected (f.toNormalization ≫ e.hom) := hTo.symm ▸ hConn
  refine ⟨(MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected _ e.hom).mp hConn', ?_, ?_⟩
  · rw [← hFrom]
    infer_instance
  · rw [← hFrom]
    infer_instance

end
end GonalityDensity

#print axioms GonalityDensity.geometricallyConnected_of_isIso_appTop_of_field
#print axioms GonalityDensity.normalizationIsoSpecΓ_of_universallyClosed

#print axioms GonalityDensity.finite_fieldGlobalSectionsMap_of_smooth_proper
#print axioms GonalityDensity.geometricallyConnected_toSpecΓ_of_isArtinian

#print axioms GonalityDensity.normalization_factors_of_smooth_proper_over_field
