import DensityPicardChartGluing
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Relative chart coverage over a local base

A union of opens in a universally closed scheme over a local ring covers
the whole scheme if it covers the closed fibre. A geometric cover by
represented opens also gives representability on all relative tests.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open IsLocalRing TopologicalSpace Scheme

namespace GonalityDensity

noncomputable section

universe u w

/-- On a universally closed scheme over a local affine base, an open
containing all points of the closed fibre contains every point. -/
theorem opens_eq_top_of_covers_localClosedFibre {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (q : X ⟶ Spec (.of R)) [UniversallyClosed q]
    (U : X.Opens) (hU : ∀ x : X, q x = IsLocalRing.closedPoint R → x ∈ U) : U = ⊤ := by
  classical
  apply top_unique
  intro x _
  by_contra hx
  let Z := q '' (U : Set X)ᶜ
  have hZ : IsClosed Z := q.isClosedMap _ U.isOpen.isClosed_compl
  have hmem : q x ∈ Z := ⟨x, hx, rfl⟩
  have hclosed := (IsLocalRing.specializes_closedPoint (q x)).mem_closed hZ hmem
  obtain ⟨y, hy, hqy⟩ := hclosed
  exact hy (hU y hqy)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Over an algebraically closed residue field, it suffices to test an
open on rational points of the closed fibre of a proper scheme. -/
theorem opens_eq_top_of_covers_localClosedFibre_rational {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAlgClosed (ResidueField R)] {X : Scheme.{u}} (q : X ⟶ Spec (.of R)) [IsProper q]
    (U : X.Opens) (hU : ∀ (a : Spec (.of (ResidueField R)) ⟶ X),
      a ≫ q = CommRingCat.localClosedPoint (.of R) → a default ∈ U) : U = ⊤ := by
  apply opens_eq_top_of_covers_localClosedFibre q U
  intro x hx
  by_contra hn
  let K := ResidueField R
  let s := CommRingCat.localClosedPoint (.of R)
  let Y := pullback s q
  let v := pullback.fst s q
  let p := pullback.snd s q
  let Z : Set Y := p ⁻¹' (U : Set X)ᶜ
  have hZ : IsClosed Z := U.isOpen.isClosed_compl.preimage p.continuous
  have hsx : s (default : Spec (.of K)) = q x := by
    rw [CommRingCat.localClosedPoint_apply, hx]
  obtain ⟨y, _, hy⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback s q) (default : Spec (.of K)) x hsx
  have hne : Z.Nonempty := ⟨y, by change p y ∉ U; rw [hy]; exact hn⟩
  obtain ⟨a, ha, hza⟩ := hZ.isLocallyClosed.exists_rationalPoint_mem v hne
  have haq : (a ≫ p) ≫ q = s := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ha, Category.id_comp]
  have hmem := hU (a ≫ p) haq
  rw [Subsingleton.elim (default : Spec (.of K)) (IsLocalRing.closedPoint K)] at hmem
  exact hza hmem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- A Zariski sheaf on relative schemes is represented if it has represented
open charts which cover its geometric field-valued points. -/
theorem isRepresentable_over_of_open_scheme_charts_geometric
    {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ Type w} {ι : Type u} {H : ι → Over S}
    (e : ∀ i, G.obj (op (H i))) (hG : Presieve.IsSheaf (Scheme.zariskiTopology.over S) G)
    (hmono : ∀ i (T : Over S), Function.Injective (fun g : T ⟶ H i ↦ G.map g.op (e i)))
    (hopen : ∀ i (T : Over S) (z : G.obj (op T)), ∃ U : T.left.Opens,
      ∀ {V : Over S} (g : V ⟶ T),
        (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left))
    (hcover : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (z : G.obj (op (Over.mk s))),
        ∃ (i : ι) (g : Over.mk s ⟶ H i), G.map g.op (e i) = z) :
    G.IsRepresentable := by
  apply isRepresentable_over_of_open_scheme_charts e hG hmono hopen
  intro T z x
  let K := AlgebraicClosure (T.left.residueField x)
  let τ := T.left.fromSpecAlgebraicClosure x
  let V := Over.mk (τ ≫ T.hom)
  let g : V ⟶ T := Over.homMk τ rfl
  obtain ⟨i, a, ha⟩ := hcover K V.hom (G.map g.op z)
  obtain ⟨U, hU⟩ := hopen i T z
  have hmem : x ∈ U :=
    (hU g).mp ⟨a, ha⟩ ⟨(default : Spec (.of K)), T.left.fromSpecAlgebraicClosure_apply x _⟩
  let j : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι rfl
  have hj : Set.range j.left ⊆ (U : Set T.left) := by
    change Set.range U.ι ⊆ (U : Set T.left)
    rw [U.range_ι]
  obtain ⟨b, hb⟩ := (hU j).mpr hj
  exact ⟨U, i, b, hmem, hb.symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A represented, universally closed source which surjects on geometric
points allows open chart coverage to be checked on the closed fibre. -/
theorem geometric_open_charts_cover_of_proper_source_and_closedFibre_charts
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    {G : (Over (Spec (.of R)))ᵒᵖ ⥤ Type w}
    {ι : Type u} {H : ι → Over (Spec (.of R))}
    (e : ∀ i, G.obj (op (H i)))
    (hopen : ∀ i (T : Over (Spec (.of R))) (z : G.obj (op T)), ∃ U : T.left.Opens,
      ∀ {V : Over (Spec (.of R))} (g : V ⟶ T),
        (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left))
    {A : Over (Spec (.of R))} [IsProper A.hom] (v : G.obj (op A))
    (hA : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R))
      (z : G.obj (op (Over.mk s))), ∃ a : Over.mk s ⟶ A, G.map a.op v = z)
    (hcover : ∀ z : G.obj (op (Over.mk (CommRingCat.localClosedPoint (.of R)))),
        ∃ (i : ι) (g : Over.mk (CommRingCat.localClosedPoint (.of R)) ⟶ H i),
          G.map g.op (e i) = z) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R))
      (z : G.obj (op (Over.mk s))), ∃ (i : ι) (g : Over.mk s ⟶ H i),
        G.map g.op (e i) = z := by
  classical
  let U (i : ι) := (hopen i A v).choose
  have hU (i : ι) {V : Over (Spec (.of R))} (g : V ⟶ A) :
      (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op v) ↔
        Set.range g.left ⊆ (U i : Set A.left) := (hopen i A v).choose_spec g
  let W : A.left.Opens := ⨆ i, U i
  have hW : W = ⊤ := by
    apply opens_eq_top_of_covers_localClosedFibre_rational A.hom
    intro a ha
    let V := Over.mk (CommRingCat.localClosedPoint (.of R))
    let g : V ⟶ A := Over.homMk a ha
    obtain ⟨i, b, hb⟩ := hcover (G.map g.op v)
    exact Opens.mem_iSup.mpr ⟨i, (hU i g).mp ⟨b, hb⟩
      ⟨(default : Spec (.of (ResidueField R))), rfl⟩⟩
  intro K _ _ s z
  obtain ⟨g, hg⟩ := hA K s z
  have hx : g.left (default : Spec (.of K)) ∈ W := by rw [hW]; exact Opens.mem_top _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have hsub : Set.range g.left ⊆ (U i : Set A.left) := by
    rintro _ ⟨x, rfl⟩
    have hx' : x = (default : Spec (.of K)) :=
      @Subsingleton.elim ↥(Spec (.of K)) inferInstance x _
    rw [hx']
    exact hi
  obtain ⟨b, hb⟩ := (hU i g).mpr hsub
  exact ⟨i, b, hb.trans hg⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Representability from open charts covering the closed fibre of a proper
source which surjects geometrically onto the functor. -/
theorem isRepresentable_over_of_proper_source_and_closedFibre_charts
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    {G : (Over (Spec (.of R)))ᵒᵖ ⥤ Type w}
    {ι : Type u} {H : ι → Over (Spec (.of R))}
    (e : ∀ i, G.obj (op (H i)))
    (hG : Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (.of R))) G)
    (hmono : ∀ i (T : Over (Spec (.of R))),
      Function.Injective (fun g : T ⟶ H i ↦ G.map g.op (e i)))
    (hopen : ∀ i (T : Over (Spec (.of R))) (z : G.obj (op T)), ∃ U : T.left.Opens,
      ∀ {V : Over (Spec (.of R))} (g : V ⟶ T),
        (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left))
    {A : Over (Spec (.of R))} [IsProper A.hom] (v : G.obj (op A))
    (hA : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R))
      (z : G.obj (op (Over.mk s))), ∃ a : Over.mk s ⟶ A, G.map a.op v = z)
    (hcover : ∀ z : G.obj (op (Over.mk (CommRingCat.localClosedPoint (.of R)))),
        ∃ (i : ι) (g : Over.mk (CommRingCat.localClosedPoint (.of R)) ⟶ H i),
          G.map g.op (e i) = z) :
    G.IsRepresentable :=
  isRepresentable_over_of_open_scheme_charts_geometric e hG hmono hopen
    (geometric_open_charts_cover_of_proper_source_and_closedFibre_charts e hopen v hA hcover)

#print axioms opens_eq_top_of_covers_localClosedFibre
#print axioms opens_eq_top_of_covers_localClosedFibre_rational
#print axioms isRepresentable_over_of_open_scheme_charts_geometric
#print axioms geometric_open_charts_cover_of_proper_source_and_closedFibre_charts
#print axioms isRepresentable_over_of_proper_source_and_closedFibre_charts

end
end GonalityDensity
