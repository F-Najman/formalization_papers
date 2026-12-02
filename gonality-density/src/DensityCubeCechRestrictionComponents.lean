import DensityCubeCechPullback
import DensityCubeCechComponents

/-! # Geometric pullback of Čech components on actual open intersections -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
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
  {ι : Type u} (U : ι → X.Opens)

set_option maxHeartbeats 1700000 in
/-- Taking a component after restriction of Čech cochains is the actual pullback of the
corresponding section, restricted to the selected open of the target. -/
theorem cechTupleComponent_fullCubeCechPullback (n : ℕ) (t : Fin (n + 1) → ι)
    (V : X.Opens) (hV : ∀ j, V ≤ U (t j)) (W : Y.Opens) (hW : W ≤ g ⁻¹ᵁ V)
    (s : ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X n) :
    cechTupleComponent (fun i ↦ g ⁻¹ᵁ U i)
        ((sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pullback g).obj M)) t W
        (fun j ↦ hW.trans ((Opens.map g.base).map (homOfLE (hV j))).le)
        (((fullCubeCechPullback g hg M U).f n).hom s) =
      g.pullbackSectionsLE M V W hW
        (cechTupleComponent U ((sectionsBasePresheafFunctor R).obj M) t V hV s) := by
  let P := (sectionsBasePresheafFunctor R).obj M
  let Q := (sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pullback g).obj M)
  let α := cubeCechSectionsPullback g hg M
  let ℱ := Opens.map g.base
  let Vt := ∏ᶜ fun j ↦ U (t j)
  let Wt := ∏ᶜ fun j ↦ g ⁻¹ᵁ U (t j)
  let cV : V ⟶ Vt := Pi.lift (fun j ↦ homOfLE (hV j))
  let cW : W ⟶ Wt := Pi.lift
    (fun j ↦ homOfLE (hW.trans ((Opens.map g.base).map (homOfLE (hV j))).le))
  let dW : Wt ⟶ g ⁻¹ᵁ Vt := homOfLE (g.preimage_finite_product fun j ↦ U (t j)).ge
  let aW : W ⟶ g ⁻¹ᵁ V := homOfLE hW
  let πV := Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) t
  let πW := Pi.π
    (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) t
  let Φ := fullCubeCechPullback g hg M U
  have hπ : Φ.f n ≫ πW = πV ≫ α.app (op Vt) ≫ Q.map dW.op :=
    fullCubeCechPullback_f_π g hg M U n t
  have hNat : P.map cV.op ≫ α.app (op V) =
      α.app (op Vt) ≫ Q.map (ℱ.map cV).op :=
    α.naturality cV.op
  have hThin : (ℱ.map cV).op ≫ aW.op = dW.op ≫ cW.op :=
    Subsingleton.elim _ _
  have hmap : Q.map dW.op ≫ Q.map cW.op = Q.map (ℱ.map cV).op ≫ Q.map aW.op := by
    rw [← Q.map_comp, ← Q.map_comp, hThin]
  have hMorphism : Φ.f n ≫ πW ≫ Q.map cW.op =
      πV ≫ P.map cV.op ≫ α.app (op V) ≫ Q.map aW.op := by
    rw [← Category.assoc (Φ.f n), hπ, Category.assoc, Category.assoc, hmap,
      ← Category.assoc _ (Q.map (ℱ.map cV).op), ← hNat, Category.assoc]
  have hApp := congrArg (fun m :
      ((cechComplexFunctor U).obj P).X n ⟶ Q.obj (op W) ↦ m.hom s) hMorphism
  change (Q.map cW.op).hom (πW.hom ((Φ.f n).hom s)) = _
  refine hApp.trans ?_
  simp only [ModuleCat.comp_apply]
  rw [cubeCechSectionsPullback_app_apply]
  exact (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ _).symm

#print axioms cechTupleComponent_fullCubeCechPullback

end
end GonalityDensity
