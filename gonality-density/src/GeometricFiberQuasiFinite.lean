import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.Topology.JacobsonSpace

/-!
# Finitely many geometric points imply local quasi-finiteness

For a locally finite type morphism of schemes, it suffices to check finiteness of the lifts
of the geometric point defined by the algebraic closure of each residue field.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- A locally finite type map with finite sets of geometric points in all fibers is locally
quasi-finite. The parameter `h` asserts finiteness of actual scheme morphisms over the base. -/
theorem LocallyQuasiFinite.of_finite_geometric_lifts {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f]
    (h : ∀ y : Y, Finite { g : Spec (.of (AlgebraicClosure (Y.residueField y))) ⟶ X //
      g ≫ f = Y.fromSpecAlgebraicClosure y }) : LocallyQuasiFinite f := by
  refine LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦ ?_
  let K := AlgebraicClosure (Y.residueField y)
  let t := Y.fromSpecAlgebraicClosure y
  let Z := pullback f t
  let p : Z ⟶ Spec (.of K) := pullback.snd f t
  let i : Z ⟶ X := pullback.fst f t
  have hp : p ≫ t = i ≫ f := pullback.condition.symm
  let lift : {g : Spec (.of K) ⟶ Z // g ≫ p = 𝟙 _} →
      {g : Spec (.of K) ⟶ X // g ≫ f = t} := fun g ↦
    ⟨g.val ≫ i, by rw [Category.assoc, ← hp, ← Category.assoc, g.property, Category.id_comp]⟩
  have : Finite {g : Spec (.of K) ⟶ X // g ≫ f = t} := h y
  have : Finite {g : Spec (.of K) ⟶ Z // g ≫ p = 𝟙 _} := by
    refine Finite.of_injective lift fun g₁ g₂ he ↦ Subtype.ext (pullback.hom_ext ?_ ?_)
    · exact congrArg Subtype.val he
    · exact g₁.property.trans g₂.property.symm
  have : LocallyOfFiniteType p := inferInstance
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace p
  have hclosed : (closedPoints Z).Finite := by
    refine (Set.finite_range (fun g : {g : Spec (.of K) ⟶ Z // g ≫ p = 𝟙 _} ↦
      g.val (IsLocalRing.closedPoint K))).subset fun z hz ↦ ?_
    exact ⟨⟨pointOfClosedPoint p z hz, pointOfClosedPoint_comp p z hz⟩,
      pointOfClosedPoint_apply p z hz _⟩
  have hZ : (Set.univ : Set Z).Finite :=
    (isClosed_univ : IsClosed (Set.univ : Set Z)).isLocallyClosed.finite_of_finite_inter_closedPoints (by simpa only [Set.univ_inter] using hclosed)
  refine (hZ.image i).subset fun x hx ↦ ?_
  have ht := Y.fromSpecAlgebraicClosure_apply y (IsLocalRing.closedPoint K)
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f t)
    x (IsLocalRing.closedPoint K) (show f x = t (IsLocalRing.closedPoint K) from hx.trans ht.symm)
  exact ⟨z, Set.mem_univ z, hz⟩

#print axioms LocallyQuasiFinite.of_finite_geometric_lifts

end AlgebraicGeometry
