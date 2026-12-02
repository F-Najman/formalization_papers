import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions
import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
import TauCeti.Topology.Sets.Opens
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace Theorem11

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap] [UniversallyClosed p]
  [IsNormalScheme X]

/-- Pullback identifies the functions on each affine chart of a normal integral scheme
with the functions on its inverse image under a universally closed birational morphism. -/
theorem bijective_app_of_birational {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Bijective (p.app V) := by
  classical
  by_cases h : Nonempty V
  · have hg : X.germToFunctionField V ≫ p.functionFieldMap =
        p.app V ≫ Y.germToFunctionField (p ⁻¹ᵁ V) := p.germToFunctionField_functionFieldMap V
    have hback : p.app V ≫ Y.germToFunctionField (p ⁻¹ᵁ V) ≫ inv p.functionFieldMap =
        X.germToFunctionField V := by
      rw [← Category.assoc, ← hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have : IsIntegrallyClosedIn Γ(X, V) X.functionField :=
      X.isIntegrallyClosedIn_functionField V (fun _ _ ↦ inferInstance)
    refine ⟨?_, fun s ↦ ?_⟩
    · simpa [Scheme.Hom.appLE] using p.appLE_injective_of_isDominant V (p ⁻¹ᵁ V) le_rfl
    · let g := Y.germToFunctionField (p ⁻¹ᵁ V) ≫ inv p.functionFieldMap
      have hi := (p.isIntegral_app_of_universallyClosed hV s).map g.hom
      change ((p.app V ≫ g).hom).IsIntegralElem (g s) at hi
      rw [show p.app V ≫ g = X.germToFunctionField V from hback] at hi
      obtain ⟨t, ht⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
        (R := Γ(X, V)) (A := X.functionField) hi
      refine ⟨t, ?_⟩
      have hinj : Function.Injective g := (ConcreteCategory.bijective_of_isIso
        (inv p.functionFieldMap)).injective.comp (Y.germToFunctionField_injective _)
      exact hinj ((congr($(hback) t)).trans ht)
  · have hb : V = ⊥ := TopologicalSpace.Opens.eq_bot_of_not_nonempty h
    subst V
    have : Subsingleton Γ(Y, p ⁻¹ᵁ ⊥) := by rw [p.preimage_bot]; infer_instance
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- On a normal integral target, the structure sheaf is the direct image of the
structure sheaf under a universally closed birational morphism of integral schemes. -/
theorem isIso_structureUnit_of_birational :
    IsIso (C := X.Modules) (X := 𝟙_ X.Modules) (Y := (Scheme.Modules.pushforward p).obj (𝟙_ Y.Modules))
      (SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom) := by
  apply Scheme.Modules.Hom.isIso_of_isBasis _ (B := fun V : X.affineOpens ↦ V.val)
    (by simpa only [Subtype.range_coe] using X.isBasis_affineOpens)
  intro V
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_app_of_birational p V.property)

/-- A vector bundle on a normal integral scheme is the direct image of its pullback
along a universally closed birational morphism from an integral scheme. -/
noncomputable def vectorBundleIsoPushforwardPullback (E : FiniteLocallyFreeSheaf X) :
    E.obj ≅ (Scheme.Modules.pushforward p).obj ((FiniteLocallyFreeSheaf.pullback p).obj E).obj :=
  (MonoidalCategory.rightUnitor E.obj).symm ≪≫
    (MonoidalCategory.tensorLeft E.obj).mapIso
      (@asIso X.Modules _ (𝟙_ X.Modules) ((Scheme.Modules.pushforward p).obj (𝟙_ Y.Modules))
        (SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom) (isIso_structureUnit_of_birational p)) ≪≫
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso p E

omit [IsNormalScheme X] in
/-- An integral proper scheme over a Noetherian affine base admits a universally
closed birational morphism from an integral projective scheme over that base. -/
theorem exists_integral_projective_birational {R : Type u} [CommRing R] [IsNoetherianRing R]
    (f : X ⟶ Spec (.of R)) [IsProper f] :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : Z.Over (Spec (.of R)))
      (_ : Z.IsProjectiveOver R) (q : Z ⟶ X) (_ : IsDominant q),
      IsIso q.functionFieldMap ∧ IsProper q ∧ (Z ↘ Spec (.of R)) = q ≫ f := by
  obtain ⟨Y, _, p, hp, _, hproj, hbase⟩ := exists_projectiveModification f
  obtain ⟨U, hU, _, hr⟩ := IsModification.exists_isIso_morphismRestrict (f := p)
  have : Nonempty U := hU.nonempty.to_subtype
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of R))
  let t := inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι
  have ht : t ≫ p = U.ι := by
    simp only [t, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have : IsOpenImmersion t := by dsimp [t]; infer_instance
  have : QuasiCompact t := inferInstance
  let q := t.imageι ≫ p
  have htq : t.toImage ≫ q = U.ι := by
    rw [show t.toImage ≫ q = (t.toImage ≫ t.imageι) ≫ p from (Category.assoc ..).symm,
      t.toImage_imageι, ht]
  have : IsDominant (t.toImage ≫ q) := by rw [htq]; infer_instance
  have : IsDominant q := IsDominant.of_comp t.toImage q
  have : IsIso (t.toImage ≫ q).functionFieldMap := by
    have : IsOpenImmersion (t.toImage ≫ q) := htq ▸ inferInstance
    infer_instance
  have : IsIso (q.functionFieldMap ≫ t.toImage.functionFieldMap) := by
    rw [← Scheme.Hom.functionFieldMap_comp]
    infer_instance
  have : IsIso q.functionFieldMap := IsIso.of_isIso_comp_right _ t.toImage.functionFieldMap
  let : t.image.Over (Spec (.of R)) := ⟨q ≫ f⟩
  have : t.imageι.IsOver (Spec (.of R)) := ⟨by change t.imageι ≫ _ = q ≫ f; rw [hbase, ← Category.assoc]⟩
  exact ⟨t.image, inferInstance, inferInstance,
    Scheme.IsProjectiveOver.of_isClosedImmersion R t.imageι, q, inferInstance,
    inferInstance, inferInstanceAs (IsProper (t.imageι ≫ p)), rfl⟩

#print axioms exists_integral_projective_birational
#print axioms vectorBundleIsoPushforwardPullback
#print axioms isIso_structureUnit_of_birational

end Theorem11
