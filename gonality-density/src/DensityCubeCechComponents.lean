import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Products

/-! # Components of ordinary Čech cochains on intersections -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.CategoryTheory

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {T : Type u} [TopologicalSpace T]
    {ι : Type u} (U : ι → Opens T) (P : (Opens T)ᵒᵖ ⥤ ModuleCat.{u} R)

/-- The sections of a Čech cochain on a particular ordered tuple, restricted to an open contained
in every member of that tuple. Repeated members are allowed. -/
def cechTupleComponent {n : ℕ}
    (t : Fin (n + 1) → ι) (W : Opens T) (hW : ∀ j, W ≤ U (t j))
    (x : ((cechComplexFunctor U).obj P).X n) : P.obj (op W) :=
  (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) t ≫
    P.map (Pi.lift fun j ↦ homOfLE (hW j)).op).hom x

/-- Restricting a component further just changes the open where it is evaluated. -/
theorem cechTupleComponent_restrict {n : ℕ}
    (t : Fin (n + 1) → ι) {W W' : Opens T} (hW : ∀ j, W ≤ U (t j)) (h : W' ≤ W)
    (x : ((cechComplexFunctor U).obj P).X n) :
    (P.map (homOfLE h).op).hom (cechTupleComponent U P t W hW x) =
      cechTupleComponent U P t W' (fun j ↦ h.trans (hW j)) x := by
  rw [cechTupleComponent, cechTupleComponent, ← ModuleCat.comp_apply, Category.assoc, ← P.map_comp]
  congr 2

set_option maxHeartbeats 1100000 in
/-- The component of the Čech differential is the alternating sum of the corresponding
components on the faces of the tuple. -/
theorem cechTupleComponent_d (n : ℕ) (t : Fin (n + 2) → ι) (W : Opens T)
    (hW : ∀ j, W ≤ U (t j)) (x : ((cechComplexFunctor U).obj P).X n) :
    cechTupleComponent U P t W hW ((((cechComplexFunctor U).obj P).d n (n + 1)).hom x) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        cechTupleComponent U P (t ∘ j.succAbove) W (fun l ↦ hW (j.succAbove l)) x := by
  let a := Pi.lift (fun j ↦ homOfLE (hW j))
  let π₁ := Pi.π (fun t : Fin (n + 2) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (t j)))) t
  have hd := cechComplexFunctor_obj_d_comp_π U P n t
  have hcomp := congrArg (· ≫ P.map a.op) hd
  rw [Preadditive.sum_comp] at hcomp
  calc
    _ = (((((cechComplexFunctor U).obj P).d n (n + 1) ≫ π₁) ≫ P.map a.op)).hom x := by
      rw [Category.assoc]
      rfl
    _ = _ := by
      refine (congrArg (fun f : ((cechComplexFunctor U).obj P).X n ⟶ P.obj (op W) ↦ f.hom x) hcomp).trans ?_
      simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply,
        ModuleCat.hom_zsmul, LinearMap.smul_apply, Category.assoc, ← P.map_comp]
      apply Finset.sum_congr rfl
      intro j _
      congr 3

/-- The coordinates used for the Čech complex determine its elements. -/
theorem cechTupleComponent_ext {n : ℕ} (x y : ((cechComplexFunctor U).obj P).X n)
    (h : ∀ t : Fin (n + 1) → ι, cechTupleComponent U P t (∏ᶜ fun j ↦ U (t j))
        (fun j ↦ leOfHom (Pi.π _ j)) x =
      cechTupleComponent U P t (∏ᶜ fun j ↦ U (t j)) (fun j ↦ leOfHom (Pi.π _ j)) y) :
    x = y := by
  let Z := fun t : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (t j)))
  let E := (cechXIso U P n) ≪≫ ModuleCat.piIsoPi Z
  apply (ConcreteCategory.bijective_of_isIso E.hom).injective
  funext t
  have ht := h t
  have hr : Pi.lift (fun j ↦ homOfLE (leOfHom (Pi.π (fun j ↦ U (t j)) j))) =
      𝟙 (∏ᶜ fun j ↦ U (t j)) := Subsingleton.elim _ _
  rw [cechTupleComponent, cechTupleComponent, hr, op_id, P.map_id, Category.comp_id] at ht
  have hproj (z : ((cechComplexFunctor U).obj P).X n) :
      (E.hom z : ∀ t, Z t) t = (Pi.π Z t).hom z := by
    change (((cechXIso U P n).hom ≫ (ModuleCat.piIsoPi Z).hom) ≫
      ModuleCat.ofHom (LinearMap.proj t)).hom z = _
    rw [Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype, cechXIso_hom_π]
    rfl
  exact (hproj x).trans (ht.trans (hproj y).symm)

#print axioms cechTupleComponent_restrict
#print axioms cechTupleComponent_d
#print axioms cechTupleComponent_ext

end
end GonalityDensity
