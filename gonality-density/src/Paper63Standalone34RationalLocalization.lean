import IgusaAuxiliaryModuliQuotient
import TauCeti.RingTheory.Invariant.Localization
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # The finite affine quotient after localization at a base element -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti IgusaAuxiliaryModuli

namespace Paper63Standalone34
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u v

private abbrev coordinates {X : Scheme.{u}} {R : CommRingCat.{u}} (s : X ⟶ Spec R) :
    R ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv ≫ s.appTop

@[reassoc] private theorem coordinates_comp {X Y : Scheme.{u}} {R : CommRingCat.{u}}
    (i : X ⟶ Y) (s : Y ⟶ Spec R) : coordinates (i ≫ s) = coordinates s ≫ i.appTop := by
  simp [coordinates]

private theorem coordinates_specMap {X : Scheme.{u}} {R T : CommRingCat.{u}}
    (a : R ⟶ T) (s : X ⟶ Spec T) :
    coordinates (s ≫ Spec.map a) = a ≫ coordinates s := by
  simp only [coordinates, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]

private theorem toSpec_coordinates {X : Scheme.{u}} {R : CommRingCat.{u}}
    (s : X ⟶ Spec R) : X.toSpecΓ ≫ Spec.map (coordinates s) = s := by
  rw [coordinates, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The categorical affine quotient by a finite group commutes with
restriction to a basic open of the affine base. -/
theorem affineQuotient_localization_cartesian
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    {H : Type v} [Group H] [Finite H] (σ : H →* Aut X) (τ : H →* Aut Y)
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (r : R) [IsLocalization.Away r T]
    (s : X ⟶ Spec (.of R)) (t : Y ⟶ Spec (.of T)) (i : Y ⟶ X)
    (hi : IsPullback i t s (Spec.algebraMap R T))
    (hs : ∀ g, (σ g).asIso.hom ≫ s = s)
    (ht : ∀ g, (τ g).asIso.hom ≫ t = t)
    (he : ∀ g, (τ g).asIso.hom ≫ i = i ≫ (σ g).asIso.hom) :
    ∃ (sQ : affineSchemeQuotient σ ⟶ Spec (.of R))
      (tQ : affineSchemeQuotient τ ⟶ Spec (.of T))
      (iQ : affineSchemeQuotient τ ⟶ affineSchemeQuotient σ),
      affineSchemeQuotientπ σ ≫ sQ = s ∧ affineSchemeQuotientπ τ ≫ tQ = t ∧
        affineSchemeQuotientπ τ ≫ iQ = i ≫ affineSchemeQuotientπ σ ∧
        IsPullback iQ tQ sQ (Spec.algebraMap R T) := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  let _ := Scheme.globalSectionsMulSemiringAction τ
  let A := Γ(X, ⊤)
  let B := Γ(Y, ⊤)
  let C := FixedPoints.subring A H
  let D := FixedPoints.subring B H
  let a : R →+* A := (coordinates s).hom
  let b : T →+* B := (coordinates t).hom
  let f : A →+* B := i.appTop.hom
  have heq (g : H) (x : A) : g • f x = f (g • x) := by
    change (τ g⁻¹).asIso.hom.appTop (i.appTop x) =
      i.appTop ((σ g⁻¹).asIso.hom.appTop x)
    exact congrArg (fun k : Y ⟶ X ↦ k.appTop x) (he g⁻¹)
  let aC : R →+* C := a.codRestrict C (by
    intro x g
    change (σ g⁻¹).asIso.hom.appTop (a x) = a x
    exact congrArg (fun k : X ⟶ Spec (.of R) ↦ coordinates k x) (hs g⁻¹))
  let bD : T →+* D := b.codRestrict D (by
    intro x g
    change (τ g⁻¹).asIso.hom.appTop (b x) = b x
    exact congrArg (fun k : Y ⟶ Spec (.of T) ↦ coordinates k x) (ht g⁻¹))
  let F : C →+* D := (f.comp C.subtype).codRestrict D (by
    intro x g
    change g • f (x : A) = f x
    rw [heq, x.property g])
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra C D := F.toAlgebra
  have hOpen : IsOpenImmersion (Spec.algebraMap R T) := IsOpenImmersion.of_isLocalization r
  have : IsOpenImmersion i := MorphismProperty.of_isPullback hi.flip hOpen
  have hU : (Spec.algebraMap R T).opensRange =
      (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) := by
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_opensRange, basicOpen_eq_of_affine]
    exact PrimeSpectrum.localization_away_comap_range T r
  have hiRange : i.opensRange = X.basicOpen (a r) := by
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_fst_of_isPullback hi]
    change ((s ⁻¹ᵁ (Spec.algebraMap R T).opensRange : X.Opens) : Set X) = _
    rw [hU, Scheme.preimage_basicOpen_top]
    rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers (aC r))) B := by
    rw [Algebra.algebraMapSubmonoid_powers]
    apply i.isLocalization_app_of_inf_opensRange_eq
      (isAffineOpen_top X).isCompact (isAffineOpen_top X).isQuasiSeparated
    change (⊤ : X.Opens) ⊓ i.opensRange = X.basicOpen (a r)
    rwa [top_inf_eq]
  have fixedRange {E : Type u} [CommRing E] [MulSemiringAction H E] (x : E) :
      x ∈ Set.range (algebraMap (FixedPoints.subring E H) E) ↔ ∀ g : H, g • x = x :=
    ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.property, fun hc ↦ ⟨⟨x, hc⟩, rfl⟩⟩
  have loc : IsLocalization (Submonoid.powers (aC r)) D :=
    TauCeti.FixedPoints.isLocalization_of_mem_range_iff (MulSemiringAction.toRingHom H A)
      (MulSemiringAction.toRingHom H B) heq Subtype.val_injective fixedRange
      Subtype.val_injective fixedRange (fun _ ↦ rfl)
  have : IsLocalization ((Submonoid.powers r).map aC) D := by
    rwa [Submonoid.map_powers]
  have hbase : bD.comp (algebraMap R T) = F.comp aC := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    have hh := congrArg coordinates hi.w
    change coordinates (i ≫ s) = coordinates (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R T))) at hh
    rw [coordinates_comp, coordinates_specMap] at hh
    exact congrArg (fun k : CommRingCat.of R ⟶ B ↦ k x) hh.symm
  let iQ := Spec.map (CommRingCat.ofHom F)
  refine ⟨Spec.map (CommRingCat.ofHom aC), Spec.map (CommRingCat.ofHom bD), iQ,
    ?_, ?_, ?_, ?_⟩
  · change (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom C.subtype)) ≫ _ = s
    rw [Category.assoc, ← Spec.map_comp]
    exact toSpec_coordinates s
  · change (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom D.subtype)) ≫ _ = t
    rw [Category.assoc, ← Spec.map_comp]
    exact toSpec_coordinates t
  · change (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom D.subtype)) ≫ iQ =
      i ≫ X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom C.subtype)
    rw [Category.assoc, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  · exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isLocalization aC bD hbase (Submonoid.powers r))

#print axioms affineQuotient_localization_cartesian

end
end Paper63Standalone34
