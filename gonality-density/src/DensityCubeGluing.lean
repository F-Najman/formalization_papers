import DensityPicardPushforwardBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # See-saw gluing for a product over a field -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

private theorem isIso_counit_unit_of_isIso_app
    {X Z : Scheme.{u}} (q : X ⟶ Z) (hq : ∀ W, IsIso (q.app W)) :
    IsIso ((pullbackPushforwardAdjunction q).counit.app (𝟙_ X.Modules)) := by
  let φ : (𝟙_ Z.Modules) ⟶ (pushforward q).obj (𝟙_ X.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom
  have hφ : IsIso φ := by
    apply Hom.isIso_iff_isIso_app.mpr
    intro W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (ConcreteCategory.bijective_of_isIso (q.app W))
  let a := pullbackPushforwardAdjunction q
  have hcomp : (Scheme.Modules.pullback q).map φ ≫ a.counit.app (𝟙_ X.Modules) =
      (pullbackObjUnitIso q).hom := by
    exact (a.homEquiv_counit _ _ φ).symm.trans
      ((a.homEquiv (𝟙_ Z.Modules) (𝟙_ X.Modules)).symm_apply_eq.mpr
        (pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom q).symm)
  have hc : IsIso ((Scheme.Modules.pullback q).map φ ≫ a.counit.app (𝟙_ X.Modules)) :=
    hcomp ▸ inferInstanceAs (IsIso (pullbackObjUnitIso q).hom)
  exact IsIso.of_isIso_comp_left ((Scheme.Modules.pullback q).map φ) _

private theorem isIso_counit_of_trivial_of_isIso_app
    {X Z : Scheme.{u}} (q : X ⟶ Z) (hq : ∀ W, IsIso (q.app W))
    {M : X.Modules} (e : M ≅ 𝟙_ X.Modules) :
    IsIso ((pullbackPushforwardAdjunction q).counit.app M) := by
  let a := pullbackPushforwardAdjunction q
  have h₀ : IsIso (a.counit.app (𝟙_ X.Modules)) := isIso_counit_unit_of_isIso_app q hq
  have hnat := a.counit.naturality e.hom
  change (Scheme.Modules.pullback q).map ((pushforward q).map e.hom) ≫
      a.counit.app (𝟙_ X.Modules) = a.counit.app M ≫ e.hom at hnat
  have : IsIso (a.counit.app M ≫ e.hom) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

/-- For a product with a proper geometrically integral factor over a field, the projection
identifies the rings of regular functions over every open of the base. -/
theorem isIso_app_of_properGeometricallyIntegral_product
    {k : Type u} [Field k] {P Z X : Scheme.{u}} (π : P ⟶ Spec (.of k))
    [IsProper π] [GeometricallyIntegral π] {h : Z ⟶ Spec (.of k)}
    {g : X ⟶ P} {q : X ⟶ Z} (H : IsPullback g q π h) (W : Z.Opens) :
    IsIso (q.app W) := by
  let e := H.isoPullback
  have hp : IsIso ((pullback.snd π h).app W) :=
    isIso_app_pullback_snd_of_flat π h
      (fun V ↦ π.isIso_app_of_universallyClosed_of_geometricallyIntegral V) W
  have hr : IsIso (e.hom.app ((pullback.snd π h) ⁻¹ᵁ W)) :=
    e.hom.isIso_app _ fun x _ ↦ ⟨e.inv x, by simp⟩
  have he : e.hom ≫ pullback.snd π h = q := H.isoPullback_hom_snd
  rw [← he, Scheme.Hom.comp_app]
  infer_instance

set_option maxHeartbeats 1200000 in
/-- A line bundle on a product, trivial locally on the base and along a section of the
projection, is globally trivial. The direct-image counit glues the local trivializations. -/
theorem nonempty_iso_unit_of_locallyTrivialProduct
    {k : Type u} [Field k] {P Z X : Scheme.{u}} (π : P ⟶ Spec (.of k))
    [IsProper π] [GeometricallyIntegral π] {h : Z ⟶ Spec (.of k)}
    {g : X ⟶ P} {q : X ⟶ Z} (H : IsPullback g q π h)
    (s : Z ⟶ X) (hs : s ≫ q = 𝟙 Z) (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type*} (U : ι → Z.Opens) (hU : TopologicalSpace.IsOpenCover U)
    (hM : ∀ i, Nonempty ((Scheme.Modules.pullback (q ⁻¹ᵁ U i).ι).obj M ≅
      𝟙_ ((q ⁻¹ᵁ U i : X.Opens) : Scheme).Modules))
    (hS : Nonempty ((Scheme.Modules.pullback s).obj M ≅ 𝟙_ Z.Modules)) :
    Nonempty (M ≅ 𝟙_ X.Modules) := by
  have hProper : IsProper q := MorphismProperty.of_isPullback H inferInstance
  let ε := (pullbackPushforwardAdjunction q).counit.app M
  have hε : IsIso ε := by
    apply (isIso_iff_of_isOpenCover (U := fun i ↦ q ⁻¹ᵁ U i)
      (hU.comap ⟨q, q.continuous⟩) ε).mpr
    intro i
    let a := (U i).ι
    let w := (q ⁻¹ᵁ U i).ι
    let p := q ∣_ U i
    have hb : IsPullback w p q a := (isPullback_morphismRestrict q (U i)).flip
    have hp : IsPullback (w ≫ g) p π (a ≫ h) := hb.paste_horiz H
    obtain ⟨ιM⟩ := hM i
    have hLoc := isIso_counit_of_trivial_of_isIso_app p
      (isIso_app_of_properGeometricallyIntegral_product π hp) ιM
    have hFlat : Flat a := inferInstanceAs (Flat ((U i).ι))
    have hBase := isIso_pushforwardBaseChange_app hb M
    let N := (pushforward q).obj M
    let τ := (pullbackComp p a).app N ≪≫ (pullbackCongr hb.w.symm).app N ≪≫
      ((pullbackComp w q).app N).symm
    have hq := counit_comp_pullback_pushforwardBaseChange hb.toCommSq M
    change (Scheme.Modules.pullback p).map ((pushforwardBaseChange hb.toCommSq).app M) ≫
      (pullbackPushforwardAdjunction p).counit.app ((Scheme.Modules.pullback w).obj M) =
        τ.hom ≫ (Scheme.Modules.pullback w).map ε at hq
    have : IsIso (τ.hom ≫ (Scheme.Modules.pullback w).map ε) := by
      rw [← hq]
      infer_instance
    exact IsIso.of_isIso_comp_left τ.hom _
  let N := (pushforward q).obj M
  let e := asIso ε
  obtain ⟨eS⟩ := hS
  let eN : N ≅ 𝟙_ Z.Modules :=
    (pullbackId Z).symm.app N ≪≫ (pullbackCongr hs.symm).app N ≪≫
      (pullbackComp s q).symm.app N ≪≫ (Scheme.Modules.pullback s).mapIso e ≪≫ eS
  exact ⟨e.symm ≪≫ (Scheme.Modules.pullback q).mapIso eN ≪≫ pullbackObjUnitIso q⟩

#print axioms isIso_app_of_properGeometricallyIntegral_product
#print axioms nonempty_iso_unit_of_locallyTrivialProduct

end
end GonalityDensity
