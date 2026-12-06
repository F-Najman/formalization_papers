import Lemma42RelativeModels
import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-! # The common abelian-scheme data in the two libraries -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GoodReductionJacobian

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- Each connected fibre of a group scheme has an identity section over its
residue field. Consequently it is geometrically connected. -/
theorem geometricFibres_of_connected_group_fibres {X S : Scheme.{u}} (p : X ⟶ S)
    (z : S ⟶ X) (hz : z ≫ p = 𝟙 S)
    (h : ∀ t : S, _root_.IsConnected (p ⁻¹' {t})) : GeometricallyConnected p := by
  apply (GeometricallyConnected.iff_geometricallyConnected_fiber p).mpr
  intro t
  let s := S.fromSpecResidueField t
  let a : Spec (S.residueField t) ⟶ p.fiber t := pullback.lift (s ≫ z) (𝟙 _) (by rw [Category.assoc, hz, Category.comp_id, Category.id_comp])
  have : ConnectedSpace (p ⁻¹' {t}) := isConnected_iff_connectedSpace.mp (h t)
  have : ConnectedSpace (p.fiber t) := (p.fiberHomeo t).connectedSpace_iff.mpr inferInstance
  exact geometricallyConnected_of_section (f := p.fiberToSpecResidueField t) (s := a) (pullback.lift_snd _ _ _)

/-- The smooth proper NYLL model has the connected geometric fibres required
by the paper's notion of an abelian scheme. The underlying scheme is unchanged. -/
def nativeAbelianModel {X : Scheme.{u}} {p : X ⟶ Spec (.of R)}
    (L : RelativeGroupLaw R p) (h : AbelianSchemePropertyBundle R p) :
    AbelianScheme (Spec (.of R)) :=
  ⟨Over.mk p, L.grpObjOverMk, h.proper, h.smooth,
    geometricFibres_of_connected_group_fibres p (L.one (𝟙 _)).val (L.one (𝟙 _)).property h.connectedFibres⟩

end
end Lemma42

#print axioms Lemma42.pointLaw_properties
#print axioms Lemma42.nativeAbelianModel
