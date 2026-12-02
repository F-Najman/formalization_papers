import DensityCubeCechLowDegree
import DensityCubeUnitCechPullback
import Mathlib.Data.Fin.VecNotation

/-! # Restricting a Čech coboundary to a family of smaller open intersections -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped Matrix

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem sectionRestriction_comp {R T : Type u} [CommRing R] [TopologicalSpace T]
    (P : (Opens T)ᵒᵖ ⥤ ModuleCat.{u} R) {A B C : Opens T} (a : B ≤ A) (b : C ≤ B)
    (s : P.obj (op A)) :
    (P.map (homOfLE b).op).hom ((P.map (homOfLE a).op).hom s) =
      (P.map (homOfLE (b.trans a)).op).hom s := by
  rw [← ModuleCat.comp_apply, ← P.map_comp]
  rfl

section

variable {R T : Type u} [CommRing R] [TopologicalSpace T] {I : Type u}
    (U : I → Opens T) (P : (Opens T)ᵒᵖ ⥤ ModuleCat.{u} R)

local notation "C" => (cechComplexFunctor U).obj P

/-- The Čech coboundary formula on any open contained in the intersection. -/
theorem cechOneComponent_d_on (s : (C).X 0) (a b : I) (W : Opens T)
    (h : W ≤ U a ⊓ U b) :
    cechTupleComponent U P ![a,b] W
        (fun j ↦ by fin_cases j <;> first | exact h.trans inf_le_left | exact h.trans inf_le_right)
        (((C).d 0 1).hom s) =
      (P.map (homOfLE (h.trans inf_le_right)).op).hom (cechZeroComponent U P s b) -
      (P.map (homOfLE (h.trans inf_le_left)).op).hom (cechZeroComponent U P s a) := by
  have hV (j : Fin 2) : U a ⊓ U b ≤ U (![a,b] j) := by
    fin_cases j <;> first | exact inf_le_left | exact inf_le_right
  have hr := cechTupleComponent_restrict U P ![a,b] hV h (((C).d 0 1).hom s)
  change (P.map (homOfLE h).op).hom (cechOneComponent U P (((C).d 0 1).hom s) a b) = _ at hr
  refine hr.symm.trans ?_
  rw [cechOneComponent_d, map_sub]
  rw [sectionRestriction_comp, sectionRestriction_comp]

end

section

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (g : Y ⟶ X) (hg : g ≫ (X ↘ Spec (.of R)) = Y ↘ Spec (.of R))
    {I J : Type u} (U : I → X.Opens) (V : J → Y.Opens) (e : J → I)
    (hV : ∀ a, V a ≤ g ⁻¹ᵁ U (e a))

local notation "P" => (sectionsBasePresheafFunctor R).obj (𝟙_ X.Modules)
local notation "Q" => (sectionsBasePresheafFunctor R).obj (𝟙_ Y.Modules)
local notation "C" => (cechComplexFunctor U).obj (P)
local notation "D" => (cechComplexFunctor (fun b ↦ g ⁻¹ᵁ U b)).obj (Q)

set_option maxHeartbeats 1300000 in
/-- A correcting degree-zero cochain for the geometric restriction supplies a correcting
family on any subfamily of opens contained in the displayed preimages. -/
theorem exists_openFamily_coboundary_of_fullCubeUnitCechPullback
    (c : (C).X 1) (s : (D).X 0)
    (h : ((D).d 0 1).hom s = ((fullCubeUnitCechPullback g hg U).f 1).hom c) :
    ∃ a : ∀ j, Γ(Y, V j), ∀ i j,
      (g.appLE (U (e i) ⊓ U (e j)) (V i ⊓ V j)
        (by
          rw [Scheme.Hom.preimage_inf]
          exact le_inf (inf_le_left.trans (hV i)) (inf_le_right.trans (hV j)))).hom
        (cechOneComponent U (P) c (e i) (e j)) =
      (Y.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op).hom (a j) -
      (Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op).hom (a i) := by
  let b : ∀ j, Γ(Y, V j) := fun j ↦
    ((Q).map (homOfLE (hV j)).op).hom (cechZeroComponent (fun b ↦ g ⁻¹ᵁ U b) (Q) s (e j))
  refine ⟨b, fun i j ↦ ?_⟩
  let t : Fin 2 → I := ![e i,e j]
  let A := U (e i) ⊓ U (e j)
  let B := V i ⊓ V j
  have hA (n : Fin 2) : A ≤ U (t n) := by
    fin_cases n <;> first | exact inf_le_left | exact inf_le_right
  have hm : B ≤ (g ⁻¹ᵁ U (e i)) ⊓ (g ⁻¹ᵁ U (e j)) :=
    le_inf (inf_le_left.trans (hV i)) (inf_le_right.trans (hV j))
  have hB : B ≤ g ⁻¹ᵁ A := by
    rw [Scheme.Hom.preimage_inf]
    exact hm
  have h₀ := cechTupleComponent_fullCubeUnitCechPullback g hg U 1 t A hA B hB c
  have h₁ := cechOneComponent_d_on (fun b ↦ g ⁻¹ᵁ U b) (Q) s (e i) (e j) B hm
  rw [h] at h₁
  change (g.appLE A B hB).hom (cechTupleComponent U (P) t A hA c) = _
  refine h₀.symm.trans (h₁.trans ?_)
  dsimp only [b]
  exact congrArg₂ (· - ·)
    ((sectionRestriction_comp (Q) (hV j) (inf_le_right : B ≤ V j)
      (cechZeroComponent (fun b ↦ g ⁻¹ᵁ U b) (Q) s (e j))).symm)
    ((sectionRestriction_comp (Q) (hV i) (inf_le_left : B ≤ V i)
      (cechZeroComponent (fun b ↦ g ⁻¹ᵁ U b) (Q) s (e i))).symm)

end

#print axioms exists_openFamily_coboundary_of_fullCubeUnitCechPullback

end
end GonalityDensity
