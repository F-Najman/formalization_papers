import DensityMordellLangHighTwistRestriction
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-! # Canonical restriction of sections to a projective closed subscheme -/

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_of_isIso_pushforward_map_closedImmersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f]
    {M N : Z.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    [IsIso ((pushforward f).map φ)] : IsIso φ := by
  refine Hom.isIso_of_bijective_app φ (U := fun V : X.affineOpens ↦ f ⁻¹ᵁ V.val)
    (fun V ↦ V.property.preimage f) (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))
    (fun V ↦ ?_)
  exact ConcreteCategory.bijective_of_isIso
    ((sectionsFunctor V.val).map ((pushforward f).map φ))

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_counit_closedImmersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f]
    (M : Z.Modules) [M.IsQuasicoherent] : IsIso ((pullbackPushforwardAdjunction f).counit.app M) := by
  have hQC : ((pushforward f).obj M).IsQuasicoherent := isQuasicoherent_pushforward M f
  let adj := pullbackPushforwardAdjunction f
  have : IsIso (adj.unit.app ((pushforward f).obj M)) :=
    isIso_unit_app_of_ker_ideal_le_annihilator f _ (f.ker_ideal_le_annihilator_pushforward M)
  have : IsIso ((pushforward f).map (adj.counit.app M)) := by
    rw [← IsIso.inv_eq_of_hom_inv_id (adj.right_triangle_components M)]
    infer_instance
  have hQCP : ((pullback f).obj ((pushforward f).obj M)).IsQuasicoherent :=
    isQuasicoherent_pullback f _
  let N := (pullback f).obj ((pushforward f).obj M)
  have hC : IsIso ((pushforward f).map (show N ⟶ M from adj.counit.app M)) := inferInstance
  exact isIso_of_isIso_pushforward_map_closedImmersion f (M := N) (N := M)
    (show N ⟶ M from adj.counit.app M)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pullback_map_structureRestriction {X : Scheme.{u}}
    (I : X.IdealSheafData) : IsIso ((pullback I.subschemeι).map I.toPushforwardSubscheme) := by
  let f := I.subschemeι
  let adj := pullbackPushforwardAdjunction f
  have : IsIso (adj.counit.app (𝟙_ I.subscheme.Modules)) :=
    isIso_counit_closedImmersion f _
  have h : I.toPushforwardSubscheme =
      adj.unit.app (𝟙_ X.Modules) ≫ (pushforward f).map (pullbackObjUnitIso f).hom := by
    rw [I.toPushforwardSubscheme_def, ← pushforward_ε, ← adj.unit_app_unit_comp_map_η, pullback_η]
  have he : (pullback f).map I.toPushforwardSubscheme ≫ adj.counit.app (𝟙_ I.subscheme.Modules) =
      (pullbackObjUnitIso f).hom := by
    have hn : (pullback f).map ((pushforward f).map (pullbackObjUnitIso f).hom) ≫
        adj.counit.app (𝟙_ I.subscheme.Modules) =
        adj.counit.app ((pullback f).obj (𝟙_ X.Modules)) ≫ (pullbackObjUnitIso f).hom :=
      adj.counit.naturality (pullbackObjUnitIso f).hom
    have ht : (pullback f).map (adj.unit.app (𝟙_ X.Modules)) ≫
        adj.counit.app ((pullback f).obj (𝟙_ X.Modules)) = 𝟙 _ :=
      adj.left_triangle_components (𝟙_ X.Modules)
    rw [h, Functor.map_comp, Category.assoc, hn, ← Category.assoc, ht]
    exact Category.id_comp _
  have : IsIso ((pullback f).map I.toPushforwardSubscheme ≫
       adj.counit.app (𝟙_ I.subscheme.Modules)) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right ((pullback f).map I.toPushforwardSubscheme) (adj.counit.app _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The canonical map of global sections to a closed subscheme is surjective whenever the
first cohomology of the vector bundle tensored with its defining ideal vanishes. -/
theorem surjective_pullbackSections_of_subsingleton_cohomology_ideal_tensor
    {X : Scheme.{u}} (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X)
    (h : Subsingleton (Cohomology (I.sheaf ⊗ E.obj) 1)) :
    Function.Surjective (I.subschemeι.pullbackSections E.obj ⊤) := by
  let f := I.subschemeι
  let L := pullback f
  let G := pushforward f
  let adj := pullbackPushforwardAdjunction f
  let T := E.obj ⊗ I.pushforwardSubscheme
  let q : E.obj ⟶ T := (ρ_ E.obj).inv ≫ (tensorLeft E.obj).map I.toPushforwardSubscheme
  have hT₀ : I.pushforwardSubscheme.IsQuasicoherent := isQuasicoherent_pushforward (𝟙_ _) f
  have hT : T.IsQuasicoherent := inferInstanceAs ((E.obj ⊗ I.pushforwardSubscheme).IsQuasicoherent)
  have hAnn (U : X.affineOpens) :
      f.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ(T, U) := by
    let e := I.tensorPushforwardSubschemeIso E
    rw [(sectionsLinearEquiv e U).annihilator_eq]
    exact f.ker_ideal_le_annihilator_pushforward _ U
  have : IsIso (adj.unit.app T) := isIso_unit_app_of_ker_ideal_le_annihilator f T hAnn
  have : IsIso (L.map I.toPushforwardSubscheme) := isIso_pullback_map_structureRestriction I
  have : IsIso (L.map q) := by
    unfold q
    rw [Functor.map_comp]
    have hIso : IsIso (L.map ((tensorLeft E.obj).map I.toPushforwardSubscheme)) := by
      change IsIso (L.map (E.obj ◁ I.toPushforwardSubscheme))
      have hδ := Functor.OplaxMonoidal.δ_natural_right L E.obj I.toPushforwardSubscheme
      have : IsIso (Functor.OplaxMonoidal.δ L E.obj I.pushforwardSubscheme) := inferInstance
      have : IsIso (Functor.OplaxMonoidal.δ L E.obj (𝟙_ X.Modules)) := inferInstance
      rw [← isIso_comp_right_iff _ (Functor.OplaxMonoidal.δ L E.obj I.pushforwardSubscheme), ← hδ]
      have : IsIso ((tensorLeft (L.obj E.obj)).map (L.map I.toPushforwardSubscheme)) := inferInstance
      infer_instance
    infer_instance
  let S := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have h₁ : Subsingleton (Cohomology S.X₁ 1) :=
    (cohomologyAddEquivOfIso (β_ E.obj I.sheaf) 1).toEquiv.subsingleton_congr.mpr h
  let H := sectionsFunctor (X := X) (⊤ : X.Opens)
  have hq : Function.Surjective (H.map q) := by
    change Function.Surjective (H.map ((ρ_ E.obj).inv ≫ S.g))
    rw [H.map_comp]
    exact (sections_surjective hS h₁).comp
      (ConcreteCategory.bijective_of_isIso (H.map (ρ_ E.obj).inv)).surjective
  have he := adj.unit.naturality q
  simp only [Functor.id_map, Functor.comp_map] at he
  have hComp : H.map (adj.unit.app E.obj) ≫ H.map (G.map (L.map q)) =
      H.map q ≫ H.map (adj.unit.app T) :=
    (H.map_comp _ _).symm.trans ((congrArg (fun d ↦ H.map d) he.symm).trans (H.map_comp _ _))
  intro y
  obtain ⟨x, hx⟩ := hq (((H.mapIso (asIso (adj.unit.app T))).inv)
    ((H.map (G.map (L.map q))) y))
  refine ⟨x, (ConcreteCategory.bijective_of_isIso (H.map (G.map (L.map q)))).injective ?_⟩
  have hpt := ConcreteCategory.congr_hom hComp x
  have hpx := congrArg (fun z : H.obj T ↦ H.map (adj.unit.app T) z) hx
  exact hpt.trans (hpx.trans (Iso.inv_hom_id_apply (H.mapIso (asIso (adj.unit.app T))) _))

set_option backward.isDefEq.respectTransparency false in
/-- On a projective closed subscheme, every sufficiently positive section is the ordinary
pullback of an ambient homogeneous form. -/
theorem exists_surjective_homogeneousPullback_projective
    (k : Type u) [Field k] (N : ℕ)
    (I : (Proj (homogeneousSubmodule k (Fin (N + 2) → k))).IdealSheafData) :
    ∃ m₀ : ℤ, ∀ (m : ℕ), m₀ ≤ (m : ℤ) →
      Function.Surjective
        (I.subschemeι.pullbackSections (Proj.twistingSheaf _ m) ⊤ ∘
          (Proj.toTwistingSheaf _ (rfl : (m : ℤ) = m) ⊤)) := by
  let W := Fin (N + 2) → k
  let H := homogeneousSubmodule k W
  have hP : IsLocallyNoetherian (Proj H) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpec k W)
  have hI := isFiniteType_of_idealSheaf I
  obtain ⟨m₀, hM⟩ := exists_subsingleton_cohomology_tensor_twistingSheaf I.sheaf
  refine ⟨m₀, fun m hm ↦ ?_⟩
  refine (surjective_pullbackSections_of_subsingleton_cohomology_ideal_tensor I
    (projectiveTwistingFiniteLocallyFree k N m) (hM (m : ℤ) hm 1 one_pos)).comp ?_
  exact (bijective_toTwistingSheaf_top m (Pi.basisFun k (Fin (N + 2)))).surjective

#print axioms surjective_pullbackSections_of_subsingleton_cohomology_ideal_tensor
#print axioms exists_surjective_homogeneousPullback_projective

end
end GonalityDensity
