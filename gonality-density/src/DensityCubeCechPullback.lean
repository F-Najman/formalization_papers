import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective

/-! # Pullback of geometric Čech cochains over the same affine base -/

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (g : Y ⟶ X) (hg : g ≫ (X ↘ Spec (.of R)) = Y ↘ Spec (.of R)) (M : X.Modules)

private abbrev cubeCechSameBaseSquare :
    CommSq g (Y ↘ Spec (.of R)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) :=
  ⟨by simpa using hg⟩

/-- Pulling back sections of a module along an arbitrary morphism over the affine base gives
a morphism of presheaves of modules over the original base. -/
def cubeCechSectionsPullback :
    (sectionsBasePresheafFunctor R).obj M ⟶
      (Opens.map g.base).op ⋙ (sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pullback g).obj M) :=
  (Functor.rightUnitor _).inv ≫
    (Functor.isoWhiskerLeft ((sectionsBasePresheafFunctor R).obj M) (ModuleCat.extendScalarsId R)).inv ≫
      sectionsPullbackExtend (cubeCechSameBaseSquare g hg) M

theorem cubeCechSectionsPullback_app_apply (U : X.Opens) (m : Γ(M, U)) :
    ((cubeCechSectionsPullback g hg M).app (op U)).hom m = g.pullbackSections M U m := by
  have h₀ := extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply
    (cubeCechSameBaseSquare g hg) M (op U) m
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at h₀
  change ((sectionsPullbackExtend (cubeCechSameBaseSquare g hg) M).app (op U)).hom
    ((ModuleCat.extendScalarsId R).inv.app (((sectionsBasePresheafFunctor R).obj M).obj (op U)) m) = _
  rw [ModuleCat.extendScalarsId_inv_app_apply]
  exact h₀

variable {ι : Type u} (U : ι → X.Opens)

private abbrev cubeCechFull (U : ι → X.Opens) (M : X.Modules) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)

/-- The Čech cochain map given by restriction to any scheme morphism over the base.
The target is indexed by the preimages of the original opens. -/
def fullCubeCechPullback :
    cubeCechFull (R := R) U M ⟶ cubeCechFull (R := R) (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj M) :=
  let Q := (sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pullback g).obj M)
  (cechComplexFunctor U).map (cubeCechSectionsPullback g hg M) ≫
    (cechComplexCompIso (Opens.map g.base) U Q (fun _ _ ↦ inferInstance)).inv

set_option maxHeartbeats 900000 in
/-- On each tuple of opens, the cochain map acts by pulling back sections to the intersection
of the corresponding inverse images. -/
theorem fullCubeCechPullback_f_π (n : ℕ) (t : Fin (n + 1) → ι) :
    let P := (sectionsBasePresheafFunctor R).obj M
    let Q := (sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pullback g).obj M)
    (fullCubeCechPullback g hg M U).f n ≫
        Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) t =
      Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) t ≫
        (cubeCechSectionsPullback g hg M).app (op (∏ᶜ fun j ↦ U (t j))) ≫
          Q.map (homOfLE (g.preimage_finite_product fun j ↦ U (t j)).ge).op := by
  dsimp only
  let Q := (sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pullback g).obj M)
  let E := cechComplexCompIso (Opens.map g.base) U Q (fun _ _ ↦ inferInstance)
  let r := (homOfLE (g.preimage_finite_product fun j ↦ U (t j)).ge).op
  have hr : Q.map (Pi.lift fun j ↦ (Opens.map g.base).map (Pi.π (fun j ↦ U (t j)) j)).op ≫
      Q.map r = 𝟙 _ := by
    rw [← Q.map_comp, ← Q.map_id]
    exact congrArg Q.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have h : E.hom.f n ≫
      Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (g ⁻¹ᵁ ∏ᶜ fun j ↦ U (a j)))) t ≫
      Q.map r =
        Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) t :=
    (cechComplexCompIso_hom_f_π_assoc _ U Q _ n t (Q.map r)).trans <|
      (congrArg (_ ≫ ·) hr).trans (Category.comp_id _)
  have hE : E.inv.f n ≫
      Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) t =
        Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (g ⁻¹ᵁ ∏ᶜ fun j ↦ U (a j)))) t ≫ Q.map r := by
    rw [← h, ← HomologicalComplex.comp_f_assoc, E.inv_hom_id, HomologicalComplex.id_f]
    exact Category.id_comp _
  change (((cechComplexFunctor U).map (cubeCechSectionsPullback g hg M)).f n ≫
      E.inv.f n) ≫ _ = _
  rw [Category.assoc, hE]
  exact (cechComplexFunctor_map_f_π_assoc U ((sectionsBasePresheafFunctor R).obj M)
    (cubeCechSectionsPullback g hg M) n t (Q.map r)).trans (Category.assoc _ _ _)

#print axioms cubeCechSectionsPullback_app_apply
#print axioms fullCubeCechPullback_f_π

end
end GonalityDensity
