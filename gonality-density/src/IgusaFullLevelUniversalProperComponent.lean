import IgusaFullLevelUniversalComponent
import IgusaPrincipalMassCompactification

/-!
# The smooth proper model of a full-level component

The connected component containing the marked interior point in the full
compactification is smooth, proper, and integral. Its component of the affine
modular scheme embeds as a dense open.
-/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable (K : Type u) [Field K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev Y := fullLevelScheme K N
private abbrev m : Y K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN hlevel).hom
private abbrev Cpt := fullLevelNormalCompactification K N hN hlevel

variable (x : Y K N)

include hN hlevel in
private theorem compactNoetherian : IsLocallyNoetherian (Cpt K N hN hlevel).Xbar :=
  LocallyOfFiniteType.isLocallyNoetherian (Cpt K N hN hlevel).p

/-- The connected component of the full compactification containing the image of the
chosen interior point. -/
def properComponentOpen : (Cpt K N hN hlevel).Xbar.Opens := by
  let C := Cpt K N hN hlevel
  have : IsLocallyNoetherian C.Xbar := compactNoetherian K N hN hlevel
  have : LocallyConnectedSpace C.Xbar := locallyConnectedSpace_of_isLocallyNoetherian _
  exact C.Xbar.connectedComponentOpen (C.j x)

private abbrev barι := (properComponentOpen K N hN hlevel x).ι

private instance barιClosed : IsClosedImmersion (barι K N hN hlevel x) := by
  let C := Cpt K N hN hlevel
  have : IsLocallyNoetherian C.Xbar := compactNoetherian K N hN hlevel
  have : LocallyConnectedSpace C.Xbar := locallyConnectedSpace_of_isLocallyNoetherian _
  exact inferInstanceAs (IsClosedImmersion (C.Xbar.connectedComponentOpen (C.j x)).ι)

private def toAmbient :
    component K N hN hlevel x ⟶ (Cpt K N hN hlevel).Xbar :=
  componentInclusion K N hN hlevel x ≫ (Cpt K N hN hlevel).j

private theorem toAmbient_range :
    Set.range (toAmbient K N hN hlevel x) ⊆ Set.range (barι K N hN hlevel x) := by
  let C := Cpt K N hN hlevel
  let f := toAmbient K N hN hlevel x
  have hx : x ∈ componentOpen K N hN hlevel x := by
    change x ∈ (componentOpen K N hN hlevel x : Set (Y K N))
    rw [componentOpen_coe]
    exact mem_connectedComponent
  let x' : component K N hN hlevel x := ⟨x, hx⟩
  have hconn : _root_.IsConnected (Set.range f) := isConnected_range f.continuous
  have hxf : C.j x ∈ Set.range f := ⟨x', rfl⟩
  rw [Scheme.Opens.range_ι]
  exact hconn.subset_connectedComponent hxf

private abbrev componentOpenEmbedding :
    component K N hN hlevel x ⟶ (properComponentOpen K N hN hlevel x).toScheme :=
  IsOpenImmersion.lift (barι K N hN hlevel x) (toAmbient K N hN hlevel x)
    (toAmbient_range K N hN hlevel x)

private theorem componentOpenEmbedding_comp :
    componentOpenEmbedding K N hN hlevel x ≫ barι K N hN hlevel x =
      toAmbient K N hN hlevel x :=
  IsOpenImmersion.lift_fac _ _ _

/-- The smooth proper compactification of the chosen connected component, as an open-and-closed
subscheme of the full compactification. -/
def componentCompactification :
    Compactification (componentInclusion K N hN hlevel x ≫ m K N hN hlevel) := by
  let C := Cpt K N hN hlevel
  let j := barι K N hN hlevel x
  let e := componentOpenEmbedding K N hN hlevel x
  have he : e ≫ j = toAmbient K N hN hlevel x :=
    componentOpenEmbedding_comp K N hN hlevel x
  have : IsOpenImmersion j :=
    inferInstanceAs (IsOpenImmersion (properComponentOpen K N hN hlevel x).ι)
  have : IsOpenImmersion (e ≫ j) := by
    rw [he]
    exact inferInstanceAs (IsOpenImmersion (componentInclusion K N hN hlevel x ≫ C.j))
  have : IsOpenImmersion e := IsOpenImmersion.of_comp e j
  have hcomp := component_finiteType_quasiSeparated K N hN hlevel x
  have : LocallyOfFiniteType (componentInclusion K N hN hlevel x ≫ m K N hN hlevel) := hcomp.1
  have : QuasiCompact (componentInclusion K N hN hlevel x ≫ m K N hN hlevel) := hcomp.2.1
  have : IsNoetherian (component K N hN hlevel x) :=
    isNoetherian_of_finiteType (componentInclusion K N hN hlevel x ≫ m K N hN hlevel)
  have : QuasiCompact e := quasiCompact_of_noetherianSpace_source _
  have : IsProper (j ≫ C.p) := by
    have : IsClosedImmersion j := barιClosed K N hN hlevel x
    infer_instance
  refine Compactification.ofHom e (j ≫ C.p) ?_
  rw [← Category.assoc, he]
  change (componentInclusion K N hN hlevel x ≫ C.j) ≫ C.p = _
  rw [Category.assoc, C.obj.ι_π]

/-- The proper component is a smooth curve over a perfect ground field. -/
theorem componentCompactification_smooth [PerfectField K] :
    SmoothOfRelativeDimension 1 (componentCompactification K N hN hlevel x).p := by
  let C := Cpt K N hN hlevel
  let j := barι K N hN hlevel x
  have : IsOpenImmersion j :=
    inferInstanceAs (IsOpenImmersion (properComponentOpen K N hN hlevel x).ι)
  have : SmoothOfRelativeDimension 0 j := inferInstance
  have : SmoothOfRelativeDimension 1 C.p :=
    fullLevelNormalCompactification_smoothOfRelativeDimension K N hN hlevel
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ C.p))

/-- The proper component is integral. -/
instance componentCompactification_integral [PerfectField K] :
    IsIntegral (componentCompactification K N hN hlevel x).Xbar := by
  let C := Cpt K N hN hlevel
  let D := componentCompactification K N hN hlevel x
  have : IsLocallyNoetherian C.Xbar := compactNoetherian K N hN hlevel
  have : LocallyConnectedSpace C.Xbar := locallyConnectedSpace_of_isLocallyNoetherian _
  have : ConnectedSpace D.Xbar :=
    inferInstanceAs (ConnectedSpace (C.Xbar.connectedComponentOpen (C.j x)).toScheme)
  have : SmoothOfRelativeDimension 1 D.p := componentCompactification_smooth K N hN hlevel x
  have : Smooth D.p := SmoothOfRelativeDimension.smooth 1 D.p
  have : IsLocallyNoetherian D.Xbar := LocallyOfFiniteType.isLocallyNoetherian D.p
  have := isRegularLocalRing_stalk_of_smooth D.p
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk _

/-- The affine component is dense in its smooth proper model. -/
theorem componentCompactification_dominant [PerfectField K] :
    IsDominant (componentCompactification K N hN hlevel x).j :=
  isDominant_of_isOpenImmersion _

#print axioms componentCompactification_smooth
#print axioms componentCompactification_integral
#print axioms componentCompactification_dominant

end

end IgusaFullLevelUniversal
