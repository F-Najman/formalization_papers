import DensityPicardProperChartCoverage
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness from represented open charts

A smooth chart with the open-lift criterion identifies with an open of
any representing scheme. A geometric covering by such charts therefore
proves smoothness of the representing scheme over the base.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Scheme IsLocalRing

namespace GonalityDensity

noncomputable section

universe u w

variable {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ Type w} {P : Over S}
  (r : G.RepresentableBy P)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem smooth_of_chart_open {H : Over S} [Smooth H.hom] (e : G.obj (op H))
    (hmono : ∀ T : Over S, Function.Injective (fun (g : T ⟶ H) ↦ G.map g.op e))
    (U : P.left.Opens)
    (hU : ∀ {V : Over S} (g : V ⟶ P),
      (∃ h : V ⟶ H, G.map h.op e = G.map g.op (r.homEquiv (𝟙 P))) ↔
        Set.range g.left ⊆ (U : Set P.left)) :
    Smooth (U.ι ≫ P.hom) := by
  let P' : Over S := Over.mk (U.ι ≫ P.hom)
  let j : P' ⟶ P := Over.homMk U.ι rfl
  let c := r.homEquiv.symm e
  have hc : r.homEquiv c = e := Equiv.apply_symm_apply _ _
  have hclass {T : Over S} (a : T ⟶ H) (b : T ⟶ P) :
      G.map a.op e = G.map b.op (r.homEquiv (𝟙 P)) ↔ a ≫ c = b := by
    rw [← r.homEquiv_eq b, ← hc, ← r.homEquiv_comp]
    exact r.homEquiv.injective.eq_iff
  have hcRange : Set.range c.left ⊆ Set.range U.ι := by
    rw [U.range_ι]
    exact (hU c).mp ⟨𝟙 H, (hclass _ _).mpr (Category.id_comp _)⟩
  obtain ⟨a, ha⟩ := (hU j).mpr (by change Set.range U.ι ⊆ _; rw [U.range_ι])
  have hac : a ≫ c = j := (hclass _ _).mp ha
  let b₀ := IsOpenImmersion.lift U.ι c.left hcRange
  have hb₀ : b₀ ≫ U.ι = c.left := IsOpenImmersion.lift_fac _ _ _
  let b : H ⟶ P' := Over.homMk b₀ (by
    change b₀ ≫ U.ι ≫ P.hom = H.hom
    rw [← Category.assoc, hb₀, Over.w c])
  have hbc : b ≫ j = c := Over.OverMorphism.ext hb₀
  have hba : b ≫ a = 𝟙 H := by
    apply hmono H
    change G.map (b ≫ a).op e = G.map (𝟙 H).op e
    have h : (b ≫ a) ≫ c = c := by rw [Category.assoc, hac, hbc]
    rw [(hclass _ _).mpr h, ← r.homEquiv_eq c, hc, op_id]
    exact (ConcreteCategory.congr_hom (G.map_id (op H)) e).symm
  have hab : a ≫ b = 𝟙 P' := by
    apply Over.OverMorphism.ext
    have h := congrArg Over.Hom.left (show (a ≫ b) ≫ j = j by
      rw [Category.assoc, hbc, hac])
    exact (cancel_mono U.ι).mp (h.trans (Category.id_comp _).symm)
  let i : P' ≅ H := ⟨a, b, hab, hba⟩
  have : IsIso a.left := inferInstanceAs (IsIso ((Over.forget S).mapIso i).hom)
  change Smooth P'.hom
  rw [← Over.w a]
  infer_instance

include r in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- A relative scheme represented by smooth open charts is smooth over
the base if those charts cover the geometric field-valued points. -/
theorem smooth_of_representableBy_open_scheme_charts_geometric {ι : Type u} {H : ι → Over S}
    (e : ∀ i, G.obj (op (H i))) [∀ i, Smooth (H i).hom]
    (hmono : ∀ i (T : Over S), Function.Injective (fun g : T ⟶ H i ↦ G.map g.op (e i)))
    (hopen : ∀ i (T : Over S) (z : G.obj (op T)), ∃ U : T.left.Opens,
      ∀ {V : Over S} (g : V ⟶ T),
        (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left))
    (hcover : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (z : G.obj (op (Over.mk s))),
        ∃ (i : ι) (g : Over.mk s ⟶ H i), G.map g.op (e i) = z) :
    Smooth P.hom := by
  let z := r.homEquiv (𝟙 P)
  let U (i : ι) := (hopen i P z).choose
  have hU (i : ι) {V : Over S} (g : V ⟶ P) :
      (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op z) ↔
        Set.range g.left ⊆ (U i : Set P.left) := (hopen i P z).choose_spec g
  have hW : (⨆ i, U i) = (⊤ : P.left.Opens) := by
    apply top_unique
    intro x _
    let K := AlgebraicClosure (P.left.residueField x)
    let τ := P.left.fromSpecAlgebraicClosure x
    let T := Over.mk (τ ≫ P.hom)
    let g : T ⟶ P := Over.homMk τ rfl
    obtain ⟨i, a, ha⟩ := hcover K T.hom (G.map g.op z)
    exact Opens.mem_iSup.mpr ⟨i, (hU i g).mp ⟨a, ha⟩
      ⟨(default : Spec (.of K)), P.left.fromSpecAlgebraicClosure_apply x _⟩⟩
  let cover := P.left.openCoverOfIsOpenCover U hW
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) cover).mpr fun i ↦ ?_
  change Smooth ((U i).ι ≫ P.hom)
  exact smooth_of_chart_open r (e i) (hmono i) (U i) (hU i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Smooth open charts covering the closed fibre of a proper source yield
a smooth representing scheme when the source is geometrically surjective. -/
theorem exists_smooth_representableBy_over_of_proper_source_and_closedFibre_charts
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    {G : (Over (Spec (.of R)))ᵒᵖ ⥤ Type w}
    {ι : Type u} {H : ι → Over (Spec (.of R))}
    (e : ∀ i, G.obj (op (H i))) [∀ i, Smooth (H i).hom]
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
    ∃ (P : Over (Spec (.of R))) (_ : G.RepresentableBy P), Smooth P.hom := by
  have hgeom := geometric_open_charts_cover_of_proper_source_and_closedFibre_charts e hopen v hA hcover
  obtain ⟨P, ⟨r⟩⟩ := isRepresentable_over_of_open_scheme_charts_geometric e hG hmono hopen hgeom
  exact ⟨P, r, smooth_of_representableBy_open_scheme_charts_geometric r e hmono hopen hgeom⟩

#print axioms smooth_of_representableBy_open_scheme_charts_geometric
#print axioms exists_smooth_representableBy_over_of_proper_source_and_closedFibre_charts

end
end GonalityDensity
