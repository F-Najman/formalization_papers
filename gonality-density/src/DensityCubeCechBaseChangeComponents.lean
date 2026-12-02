import DensityCubeCechRestrictionComponents
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange

/-! # The actual Čech comparison on pure tensors of sections -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ChangeOfRings

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private def scalePresheaf
    {S : Type u} [CommRing S] {X : Scheme.{u}}
    (N : X.Opensᵒᵖ ⥤ ModuleCat.{u} S) (W : X.Opens) (r : S) (m : N.obj (op W)) :
    N.obj (op W) := r • m

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))

local notation "P" => (sectionsBasePresheafFunctor R).obj M
local notation "Q" => (sectionsBasePresheafFunctor S).obj ((Scheme.Modules.pullback g).obj M)
local notation "F" => ModuleCat.extendScalars (algebraMap R S)
local notation "C" => (cechComplexFunctor U).obj (P)

omit [M.IsQuasicoherent] in
private theorem sectionsPullbackExtend_app_tmul (V : X.Opens) (r : S) (m : (P).obj (op V)) :
    ((sectionsPullbackExtend H.toCommSq M).app (op V)).hom (r ⊗ₜ[R, algebraMap R S] m) =
      scalePresheaf (Q) (g ⁻¹ᵁ V) r (g.pullbackSections M V m) := by
  let α := (sectionsPullbackExtend H.toCommSq M).app (op V)
  have h := extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply
    H.toCommSq M (op V) m
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at h
  change α.hom ((1 : S) ⊗ₜ[R, algebraMap R S] m) = _ at h
  calc
    _ = α.hom (r • ((1 : S) ⊗ₜ[R, algebraMap R S] m)) := by
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    _ = _ := (α.hom.map_smul _ _).trans (congrArg (scalePresheaf (Q) (g ⁻¹ᵁ V) r) h)

set_option maxHeartbeats 1900000 in
-- Expose scalar multiplication on the section module without unfolding the chosen coefficient structure.
theorem scalePresheaf_one
    {S : Type u} [CommRing S] {X : Scheme.{u}}
    (N : X.Opensᵒᵖ ⥤ ModuleCat.{u} S) (W : X.Opens) (m : N.obj (op W)) :
    scalePresheaf N W 1 m = m := one_smul S m

/-- On an open inside a Čech intersection, the base-change comparison sends a pure tensor
to the actual pullback of the component multiplied by its scalar. -/
theorem cechTupleComponent_baseChange_tmul (n : ℕ) (t : Fin (n + 1) → ι)
    (V : X.Opens) (hV : ∀ j, V ≤ U (t j)) (W : Y.Opens) (hW : W ≤ g ⁻¹ᵁ V)
    (r : S) (s : (C).X n) :
    cechTupleComponent (fun i ↦ g ⁻¹ᵁ U i) (Q) t W
        (fun j ↦ hW.trans ((Opens.map g.base).map (homOfLE (hV j))).le)
        (((cechComplexBaseChangeIso H U M hU).hom.f n).hom (r ⊗ₜ[R, algebraMap R S] s)) =
      scalePresheaf (Q) W r
        (g.pullbackSectionsLE M V W hW (cechTupleComponent U (P) t V hV s)) := by
  let α := sectionsPullbackExtend H.toCommSq M
  let ℱ := Opens.map g.base
  let Vt := ∏ᶜ fun j ↦ U (t j)
  let Wt := ∏ᶜ fun j ↦ g ⁻¹ᵁ U (t j)
  let cV : V ⟶ Vt := Pi.lift (fun j ↦ homOfLE (hV j))
  let cW : W ⟶ Wt := Pi.lift
    (fun j ↦ homOfLE (hW.trans ((Opens.map g.base).map (homOfLE (hV j))).le))
  let dW : Wt ⟶ g ⁻¹ᵁ Vt := homOfLE (g.preimage_finite_product fun j ↦ U (t j)).ge
  let aW : W ⟶ g ⁻¹ᵁ V := homOfLE hW
  let πV := Pi.π (fun a : Fin (n + 1) → ι ↦ (P).obj (op (∏ᶜ fun j ↦ U (a j)))) t
  let πW := Pi.π
    (fun a : Fin (n + 1) → ι ↦ (Q).obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) t
  let Φ := (cechComplexBaseChangeIso H U M hU).hom
  have hπ : Φ.f n ≫ πW = (F).map πV ≫ α.app (op Vt) ≫ (Q).map dW.op :=
    cechComplexBaseChangeIso_hom_f_π H U M hU n t
  have hNat : (F).map ((P).map cV.op) ≫ α.app (op V) =
      α.app (op Vt) ≫ (Q).map (ℱ.map cV).op :=
    α.naturality cV.op
  have hThin : (ℱ.map cV).op ≫ aW.op = dW.op ≫ cW.op :=
    Subsingleton.elim _ _
  have hmap : (Q).map dW.op ≫ (Q).map cW.op = (Q).map (ℱ.map cV).op ≫ (Q).map aW.op := by
    rw [← (Q).map_comp, ← (Q).map_comp, hThin]
  have hMorphism : Φ.f n ≫ πW ≫ (Q).map cW.op =
      (F).map (πV ≫ (P).map cV.op) ≫ α.app (op V) ≫ (Q).map aW.op := by
    rw [← Category.assoc (Φ.f n), hπ, Category.assoc, Category.assoc, hmap,
      ← Category.assoc _ ((Q).map (ℱ.map cV).op), ← hNat, Category.assoc, ← Functor.map_comp_assoc]
  have hApp := congrArg (fun m :
      (F).obj ((C).X n) ⟶ (Q).obj (op W) ↦ m.hom (r ⊗ₜ[R, algebraMap R S] s)) hMorphism
  change ((Q).map cW.op).hom (πW.hom ((Φ.f n).hom (r ⊗ₜ[R, algebraMap R S] s))) = _
  refine hApp.trans ?_
  simp only [ModuleCat.comp_apply]
  let m := cechTupleComponent U (P) t V hV s
  let pullα := (α.app (op V)).hom
  let res := ((Q).map aW.op).hom
  have h₁ : ((F).map (πV ≫ (P).map cV.op)).hom (r ⊗ₜ[R, algebraMap R S] s) =
      r ⊗ₜ[R, algebraMap R S] m :=
    ModuleCat.ExtendScalars.map_tmul (algebraMap R S) (πV ≫ (P).map cV.op) r s
  have h₂ : pullα (r ⊗ₜ[R, algebraMap R S] m) =
      scalePresheaf (Q) (g ⁻¹ᵁ V) r (g.pullbackSections M V m) :=
    sectionsPullbackExtend_app_tmul H M V r m
  have h₃ : res (scalePresheaf (Q) (g ⁻¹ᵁ V) r (g.pullbackSections M V m)) =
      scalePresheaf (Q) W r (res (g.pullbackSections M V m)) :=
    res.map_smul r _
  exact (congrArg (fun a ↦ res (pullα a)) h₁).trans ((congrArg res h₂).trans
    (h₃.trans (congrArg (scalePresheaf (Q) W r)
      (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ _).symm)))

#print axioms cechTupleComponent_baseChange_tmul

end
end GonalityDensity
