import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Quasi-affine neighbourhoods descend through a finite base extension

The largest open whose full preimage lies in a chosen quasi-affine open
is the complement of the finite image of the complement. This gives
quasi-affine neighbourhoods of finite tuples from geometric ones.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Suppose an open of a finite faithfully flat base change contains
every lift of each chosen point. A quasi-affine open upstairs gives a
quasi-affine neighbourhood of the chosen points downstairs. -/
theorem exists_quasiAffineOpen_containing_of_finiteFlat_baseChange
    {S S' X : Scheme.{u}} [IsAffine S] [IsAffine S']
    (p : S' ⟶ S) [IsFinite p] [Flat p] [Surjective p]
    (f : X ⟶ S) [NoetherianSpace X] [NoetherianSpace (pullback f p : Scheme.{u})]
    (A : Set X) (U : (pullback f p).Opens) [U.toScheme.IsQuasiAffine]
    (hA : pullback.fst f p ⁻¹' A ⊆ (U : Set ↥(pullback f p : Scheme.{u}))) :
    ∃ W : X.Opens, W.toScheme.IsQuasiAffine ∧ A ⊆ (W : Set X) := by
  let Y := pullback f p
  let q : Y ⟶ X := pullback.fst f p
  let h : Y ⟶ S' := pullback.snd f p
  let W : X.Opens := ⟨(q '' (U : Set Y)ᶜ)ᶜ,
    (q.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have hW : A ⊆ (W : Set X) := by
    intro x hx hn
    obtain ⟨y, hy, rfl⟩ := hn
    exact hy (hA hx)
  let V := q ⁻¹ᵁ W
  have hVU : V ≤ U := by
    intro x hx
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  have : CompactSpace V := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have : V.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion (Y.homOfLE hVU)
  let X₀ := Over.mk (W.ι ≫ f)
  have hpb : IsPullback (q ∣_ W) (V.ι ≫ h) X₀.hom p :=
    (isPullback_morphismRestrict q W).paste_vert (IsPullback.of_hasPullback f p)
  let e := hpb.isoPullback
  have : CompactSpace ((Over.pullback p).obj X₀).left :=
    (Scheme.homeoOfIso e).compactSpace
  have : ((Over.pullback p).obj X₀).left.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion e.inv
  obtain ⟨Z, hZ, a, ha⟩ :=
    (DescentDatum.baseChange p X₀).exists_isQuasiAffine_baseChange_hom_isIso
  let i := a.descendIso (DescentDatum.Hom.id (DescentDatum.baseChange p X₀))
  have : IsIso i.inv.left := (Over.forget S).map_isIso i.inv
  have : CompactSpace W := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  exact ⟨W, Scheme.IsQuasiAffine.of_isImmersion i.inv.left, hW⟩

#print axioms exists_quasiAffineOpen_containing_of_finiteFlat_baseChange

end
end GonalityDensity
