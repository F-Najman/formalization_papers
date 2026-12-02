import DensityCubeCechRestrictionComponents
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! # Čech face restriction for the actual structure sheaf -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

section Coefficients

variable {R : Type u} [CommRing R] {T : Type u} [TopologicalSpace T] {ι : Type u}
  (U : ι → Opens T) {P Q : (Opens T)ᵒᵖ ⥤ ModuleCat.{u} R} (α : P ⟶ Q)

/-- Taking a component commutes with applying a morphism of coefficient presheaves. -/
theorem cechTupleComponent_map_coefficients (n : ℕ) (t : Fin (n + 1) → ι)
    (V : Opens T) (hV : ∀ j, V ≤ U (t j)) (s : ((cechComplexFunctor U).obj P).X n) :
    cechTupleComponent U Q t V hV ((((cechComplexFunctor U).map α).f n).hom s) =
      (α.app (op V)).hom (cechTupleComponent U P t V hV s) := by
  let c := Pi.lift (fun j ↦ homOfLE (hV j))
  let πP := Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) t
  let πQ := Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (a j)))) t
  have h₁ : ((cechComplexFunctor U).map α).f n ≫ πQ ≫ Q.map c.op =
      (πP ≫ α.app (op (∏ᶜ fun j ↦ U (t j)))) ≫ Q.map c.op :=
    cechComplexFunctor_map_f_π_assoc U P α n t (Q.map c.op)
  have h₂ := α.naturality c.op
  have h₃ : ((cechComplexFunctor U).map α).f n ≫ (πQ ≫ Q.map c.op) =
      (πP ≫ P.map c.op) ≫ α.app (op V) := by
    rw [h₁, Category.assoc, ← h₂, ← Category.assoc]
  exact congrArg (fun a : ((cechComplexFunctor U).obj P).X n ⟶ Q.obj (op V) ↦ a.hom s) h₃

end Coefficients

section Unit

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (g : Y ⟶ X) (hg : g ≫ (X ↘ Spec (.of R)) = Y ↘ Spec (.of R))
  {ι : Type u} (U : ι → X.Opens)

private abbrev coefficientsOnX :=
  (sectionsBasePresheafFunctor R).obj (𝟙_ X.Modules)

private abbrev coefficientsOnY :=
  (sectionsBasePresheafFunctor R).obj (𝟙_ Y.Modules)

/-- The actual restriction morphism on Čech complexes of regular functions. -/
def fullCubeUnitCechPullback :
    (cechComplexFunctor U).obj (coefficientsOnX (R := R) (X := X)) ⟶
      (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj (coefficientsOnY (R := R) (Y := Y)) :=
  fullCubeCechPullback g hg (𝟙_ X.Modules) U ≫
    (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map
      ((sectionsBasePresheafFunctor R).map (pullbackObjUnitIso g).hom)

private theorem pullbackObjUnitIso_hom_app_pullbackLE
    (V : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ V) (s : Γ(X, V)) :
    (pullbackObjUnitIso g).hom.app W (g.pullbackSectionsLE (𝟙_ X.Modules) V W h s) =
      g.appLE V W h s := by
  have hu := g.pullbackObjUnitIso_hom_app_pullbackSections_ε V s
  simp only [sectionsFunctor_ε] at hu
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  have hn := (pullbackObjUnitIso g).hom.mapPresheaf.naturality_apply (homOfLE h).op
    (g.pullbackSections (𝟙_ X.Modules) V s)
  simp only [mapPresheaf_app, unop_op] at hn
  exact hn.trans (congrArg (Y.presheaf.map (homOfLE h).op) hu)

/-- Restricting the component of a regular-function cochain is the scheme's map on
regular functions on the displayed opens. -/
theorem cechTupleComponent_fullCubeUnitCechPullback
    (n : ℕ) (t : Fin (n + 1) → ι)
    (V : X.Opens) (hV : ∀ j, V ≤ U (t j)) (W : Y.Opens) (hW : W ≤ g ⁻¹ᵁ V)
    (s : ((cechComplexFunctor U).obj (coefficientsOnX (R := R) (X := X))).X n) :
    cechTupleComponent (fun i ↦ g ⁻¹ᵁ U i) (coefficientsOnY (R := R) (Y := Y)) t W
        (fun j ↦ hW.trans ((Opens.map g.base).map (homOfLE (hV j))).le)
        (((fullCubeUnitCechPullback g hg U).f n).hom s) =
      (g.appLE V W hW).hom
        (cechTupleComponent U (coefficientsOnX (R := R) (X := X)) t V hV s) := by
  simp only [fullCubeUnitCechPullback, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  rw [cechTupleComponent_map_coefficients, cechTupleComponent_fullCubeCechPullback]
  exact pullbackObjUnitIso_hom_app_pullbackLE g V W hW _

end Unit

#print axioms cechTupleComponent_map_coefficients
#print axioms cechTupleComponent_fullCubeUnitCechPullback

end
end GonalityDensity
