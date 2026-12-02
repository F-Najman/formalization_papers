import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component

/-! # Lifting geometric points to a connected component of a finite étale cover -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace IgusaTameConnected
noncomputable section

universe u

/-- A surjective locally finite type morphism is surjective on points over any
algebraically closed field, above any scheme-valued geometric point. -/
theorem exists_geomPoint_lift {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Surjective f] [LocallyOfFiniteType f] {L : Type u} [Field L] [IsAlgClosed L]
    (u : Spec (.of L) ⟶ Y) : ∃ v : Spec (.of L) ⟶ X, v ≫ f = u := by
  let F := pullback f u
  let g : F ⟶ Spec (.of L) := pullback.snd f u
  have : Surjective g := inferInstanceAs (Surjective (pullback.snd f u))
  have : Nonempty F := g.surjective.nonempty
  have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (pullback.snd f u))
  have : JacobsonSpace F := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set F).Nonempty)
    isOpen_univ.isLocallyClosed
  let s := pointOfClosedPoint g z hz
  refine ⟨s ≫ pullback.fst f u, ?_⟩
  rw [Category.assoc, pullback.condition]
  change s ≫ g ≫ u = u
  rw [← Category.assoc, show s ≫ g = 𝟙 _ from pointOfClosedPoint_comp g z hz,
    Category.id_comp]

/-- A nonempty clopen part of the source of a finite étale morphism to a
connected scheme still maps surjectively to the target. -/
theorem surjective_clopen_restriction {X Y : Scheme.{u}} [ConnectedSpace Y]
    (f : X ⟶ Y) [IsFinite f] [Etale f] (U : X.Opens)
    (hU : IsClosed (U : Set X)) (hne : (U : Set X).Nonempty) :
    Surjective (U.ι ≫ f) := by
  have : IsClosedImmersion U.ι := U.isClosedImmersion_ι_iff.mpr hU
  let g := U.ι ≫ f
  have : IsFinite g := inferInstance
  have : Etale g := inferInstance
  have hopen : IsOpenMap g := g.isOpenMap
  have hclosed : IsClosedMap g := g.isClosedMap
  have hclopen : IsClopen (Set.range g) := ⟨hclosed.isClosed_range, hopen.isOpen_range⟩
  have hr : (Set.range g).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨Set.range_eq_univ.mp (hclopen.eq_univ hr)⟩

/-- Every geometric point of the connected target has a lift in every connected
component of a finite étale cover when those components are open. -/
theorem exists_geomPoint_lift_on_component {X Y : Scheme.{u}} [LocallyConnectedSpace X]
    [ConnectedSpace Y] (f : X ⟶ Y) [IsFinite f] [Etale f] (x : X)
    {L : Type u} [Field L] [IsAlgClosed L] (u : Spec (.of L) ⟶ Y) :
    ∃ v : Spec (.of L) ⟶ X, v ≫ f = u ∧ Set.range v ⊆ connectedComponent x := by
  let U := X.connectedComponentOpen x
  have hU : IsClosed (U : Set X) := isClosed_connectedComponent
  have hne : (U : Set X).Nonempty := ⟨x, mem_connectedComponent⟩
  have : Surjective (U.ι ≫ f) := surjective_clopen_restriction f U hU hne
  obtain ⟨v, hv⟩ := exists_geomPoint_lift (U.ι ≫ f) u
  refine ⟨v ≫ U.ι, (Category.assoc _ _ _).trans hv, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (v z).property

#print axioms exists_geomPoint_lift
#print axioms surjective_clopen_restriction
#print axioms exists_geomPoint_lift_on_component

end
end IgusaTameConnected
