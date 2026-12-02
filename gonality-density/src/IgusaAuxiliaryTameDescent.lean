import IgusaAuxiliaryTameOrbit
import IgusaAuxiliaryModuliMarked
import IgusaAuxiliaryFieldDescent
import IgusaAuxiliaryFixedFieldTheorem75
import IgusaAuxiliaryEquivariantFields

/-! # Tame quotient fields are preserved by a geometric refinement -/
open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower IgusaGonality IgusaAuxiliaryModuli
open scoped MatrixGroups
namespace IgusaAuxiliaryDescent
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero N] [NeZero M] [Fact p.Prime] [CharP K p]
    (T : Mark K p M) (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3N : 3 ≤ N)
local notation "U" => reduceMark T hNM hN h3N
local notation "π₀" => forgetMarkedBase T hNM hN h3N
local notation "hs" => Theorem12.tameComponent_stable T

/-- Two lifts in a geometric fibre of the component map differ by an element of
the determinant-one congruence kernel. -/
theorem tame_fibre_orbit {L : Type} [Field L] [IsAlgClosed L] (a b : Spec (.of L) ⟶ T.base)
    (hab : a ≫ π₀ = b ≫ π₀) :
    ∃ (g : SL(2, ZMod M)), Matrix.SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g = 1 ∧
      a ≫ componentMap T.tame T.fine T.point hs g = b := by
  let f := forgetLevel hNM hN T.tame h3N T.fine
  have H : (a ≫ T.inclusion) ≫ f = (b ≫ T.inclusion) ≫ f := by
    simpa only [Category.assoc, forgetMarkedBase_over] using congrArg (· ≫ (U).inclusion) hab
  have memC (c : Spec (.of L) ⟶ T.base) :
      T.inclusion (c (closedPoint L)) ∈ connectedComponent T.point :=
    (c (closedPoint L)).property
  have hc : (b ≫ T.inclusion) (closedPoint L) ∈ connectedComponent ((a ≫ T.inclusion) (closedPoint L)) := by
    change T.inclusion (b (closedPoint L)) ∈ connectedComponent (T.inclusion (a (closedPoint L)))
    rw [← connectedComponent_eq (memC a)]
    exact memC b
  obtain ⟨g,hg,hz⟩ := IgusaAuxiliaryTameOrbit.exists_sl_of_forgetLevel_eq (p := p)
    hNM hN T.tame h3N T.fine (a ≫ T.inclusion) (b ≫ T.inclusion) H hc
  refine ⟨g,hg,(cancel_mono T.inclusion).mp ?_⟩
  simpa only [Category.assoc, componentMap_over] using hz.symm

/-- Invariant rational functions descend along the actual morphism between marked
components. -/
theorem tame_descent (z : T.base.functionField)
    (hz : ∀ g : SL(2, ZMod M), Matrix.SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g = 1 →
      (componentMap T.tame T.fine T.point hs g).functionFieldMap z = z) :
    let _ := surjective_forgetMarkedBase T hNM hN h3N
    z ∈ Set.range (π₀).functionFieldMap.hom := by
  let _ := surjective_forgetMarkedBase T hNM hN h3N
  let _ := (finiteEtale_forgetMarkedBase T hNM hN h3N).2
  let S := (Matrix.SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) (n := Fin 2)).ker
  let e (g : S) := componentIso T.tame T.fine T.point hs g.val
  apply mem_range_of_fibre_orbit π₀ e
  · intro L _ _ a b he
    obtain ⟨g,hg,h⟩ := tame_fibre_orbit T hNM hN h3N a b he
    exact ⟨⟨g,hg⟩,h⟩
  · intro g
    exact hz g.val g.property

/-- The pullback on the function fields of the actual fine tame components. -/
def tamePullback : (U).base.functionField →ₐ[K] T.base.functionField := by
  let _ := surjective_forgetMarkedBase T hNM hN h3N
  let _ : (π₀).IsOver (Spec (.of K)) := ⟨forgetMarkedBase_baseMap T hNM hN h3N⟩
  exact (π₀).functionFieldAlgHom K

local notation "j" => tamePullback T hNM hN h3N
local notation "ht" => Theorem12.tameComponent_stable (U)
local notation "red" => tameReduction p 0 hNM

theorem tamePullback_equivariant (g : LevelGroup p 0 M) (z : (U).base.functionField) :
    j ((U).tameFieldAction ht (red g) z) = T.tameFieldAction hs g (j z) := by
  let _ := surjective_forgetMarkedBase T hNM hN h3N
  have H := forgetMarkedBase_equivariant T hNM hN h3N hs ht g.2
  let d := componentMap T.tame T.fine T.point hs g.2
  let c := componentMap hN h3N (U).point ht (red g).2
  have he : c.functionFieldMap ≫ (π₀).functionFieldMap = (π₀).functionFieldMap ≫ d.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
    congr 1
    exact H.symm
  exact congrArg (fun m : (U).base.functionField ⟶ T.base.functionField => m z) he

/-- The kernel fixed field is exactly the image of the geometric forgetful pullback. -/
theorem tamePullback_fieldRange :
    (j).fieldRange = IgusaAuxiliaryFixedField.kernelFixed red (T.tameFieldAction hs) := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    rw [IgusaAuxiliaryFixedField.kernelFixed, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g,hg,rfl⟩
    have H := (tamePullback_equivariant T hNM hN h3N g w).symm
    rw [show red g = 1 from hg, map_one] at H
    exact H
  · intro hz
    change z ∈ Set.range (j) 
    apply tame_descent T hNM hN h3N
    intro g hg
    let a : LevelGroup p 0 M := (1,g)
    have ha : a ∈ (red).ker := Prod.ext (by rfl) hg
    exact (IntermediateField.mem_fixedField_iff _ _).mp hz _ ⟨a,ha,rfl⟩

/-- Refinement does not change the tame quotient field. The isomorphism is
induced by the actual morphism that restricts the modular marking. -/
def tame_refinement (H : Subgroup (LevelGroup p 0 N)) :
    (U).tameFixed ht H ≃ₐ[K] T.tameFixed hs (H.comap red) :=
  fixedFieldPullbackEquiv red (T.tameFieldAction hs) ((U).tameFieldAction ht) j
    (tamePullback_equivariant T hNM hN h3N) (tamePullback_fieldRange T hNM hN h3N)
    (tameReduction_surjective p 0 hNM) H

#print axioms tame_fibre_orbit
#print axioms tamePullback_fieldRange
#print axioms tame_refinement
end
end IgusaAuxiliaryDescent
