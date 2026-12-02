import DensityPointedDivisorRepresentative
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-!
# Geometric connectedness of the divisor representatives

The genuine addition map which marks a point on a divisor is finite flat
surjective. Its induction from degree zero proves geometric connectedness
of every degree-divisor scheme of a geometrically connected curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

/-- Geometric connectedness descends along a surjective morphism of schemes over the base. -/
theorem geometricallyConnected_of_surjective_comp {S X Y : Scheme.{u}} (f : Y ⟶ S)
    (g : X ⟶ Y) [Surjective g] [GeometricallyConnected (g ≫ f)] :
    GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ s ↦ ?_⟩
  let m : Over.mk (g ≫ f) ⟶ Over.mk f := Over.homMk g rfl
  let m' := (Over.pullback s).map m
  have h : Surjective m'.left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left s m).flip
      (inferInstanceAs (Surjective g))
  have : ConnectedSpace ↥((Over.pullback s).obj (Over.mk (g ≫ f))).left := by
    change ConnectedSpace ↥(pullback (g ≫ f) s)
    exact pullback_of_geometrically
      (GeometricallyConnected.geometrically_connectedSpace (f := g ≫ f)) K s
  exact h.surj.connectedSpace m'.left.continuous

private theorem geometricallyConnected_comp_of_universallyOpen_left
    {S X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) [GeometricallyConnected f]
    [UniversallyOpen f] [GeometricallyConnected g] : GeometricallyConnected (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ s ↦ ?_⟩
  rw [← (pullbackRightPullbackFstIso g s f).hom.homeomorph.connectedSpace_iff]
  have : ConnectedSpace ↥(pullback g s) :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := g)) K s
  infer_instance

/-- Every represented degree of the actual relative divisor functor on a geometrically
connected smooth proper curve is geometrically connected. -/
theorem geometricallyConnected_degreeDivisorRepresentative
    {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f]
    (H : ℕ → Over S)
    (r : ∀ d, (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy (H d))
    (d : ℕ) : GeometricallyConnected (H d).hom := by
  induction d with
  | zero =>
    have hT : IsTerminal (H 0) := IsTerminal.ofUniqueHom (fun _ ↦ (r 0).homEquiv.symm default)
      fun _ _ ↦ (r 0).homEquiv.injective (Subsingleton.elim _ _)
    let e := hT.uniqueUpToIso (Over.mkIdTerminal (X := S))
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).hom)
    have he : e.hom.left = (H 0).hom := (Category.comp_id _).symm.trans (Over.w e.hom)
    rw [← he]
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ s ↦ ?_⟩
    exact (pullback.snd e.hom.left s).homeomorph.connectedSpace_iff.mpr inferInstance
  | succ d ih =>
    let a := (r d).effectiveCartierAddition (r (d + 1))
    have ha : Surjective a.left := inferInstanceAs (Surjective ((r d).effectiveCartierAddition _).left)
    have hcomp : a.left ≫ (H (d + 1)).hom = pullback.fst (H d).hom f ≫ (H d).hom := Over.w a
    have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
    have : GeometricallyConnected (a.left ≫ (H (d + 1)).hom) := by
      rw [hcomp]
      exact geometricallyConnected_comp_of_universallyOpen_left _ _
    exact geometricallyConnected_of_surjective_comp _ a.left

#print axioms geometricallyConnected_of_surjective_comp
#print axioms geometricallyConnected_degreeDivisorRepresentative

end

end GonalityDensity
