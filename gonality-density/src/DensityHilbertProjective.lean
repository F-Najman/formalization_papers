import DensityHilbertOpenAmbient

/-!
# Hilbert schemes of points in projective schemes

The represented Hilbert functors of affine opens form a Zariski cover of the Hilbert functor
of a projective scheme. The degree-divisor result uses the finite flat Hilbert comparison.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section OpenCharts

universe u

variable {Y S : Scheme.{u}} (f : Y ⟶ S) [IsSeparated f] (d : ℕ) (U : Y.Opens)

local notation "Hilb" => Subfunctor.toFunctor (finiteFlatHilbertSubfunctor f d)
local notation "HilbOpen" => Subfunctor.toFunctor (finiteFlatHilbertSubfunctor (U.ι ≫ f) d)

/-- Extending Hilbert families along the open immersion defines a natural inclusion in the
ambient Hilbert functor. -/
def finiteFlatHilbertOpenMap : HilbOpen ⟶ Hilb :=
  (finiteFlatHilbertOpenAmbientIso f U.ι d).inv ≫
    (finiteFlatHilbertSupportedSubfunctor f U.ι d).ι

variable {H : Over S} (r : (finiteFlatHilbertSubfunctor (U.ι ≫ f) d).toFunctor.RepresentableBy H)

private def finiteFlatHilbertOpenChartPoint {T : Over S} (a : T ⟶ H) :
    (Hilb).obj (op T) :=
  let z := r.homEquiv a
  (finiteFlatHilbertOpenMap f d U).app (op T) z

/-- The natural chart in the Hilbert functor of the separated ambient scheme. -/
def finiteFlatHilbertOpenChart : yoneda.obj H ⟶ Hilb :=
  yonedaEquiv.symm (finiteFlatHilbertOpenChartPoint f d U r (𝟙 H))

private theorem finiteFlatHilbertOpenChart_apply {T : Over S} (a : T ⟶ H) :
    (finiteFlatHilbertOpenChart f d U r).app (op T) a =
      finiteFlatHilbertOpenChartPoint f d U r a := by
  change (Hilb).map a.op (finiteFlatHilbertOpenChartPoint f d U r (𝟙 H)) = _
  dsimp only [finiteFlatHilbertOpenChartPoint]
  rw [← NatTrans.naturality_apply, ← r.homEquiv_eq]

theorem finiteFlatHilbertOpenChart_injective (T : Over S) :
    Function.Injective ((finiteFlatHilbertOpenChart f d U r).app (op T)) := by
  intro a b h
  rw [finiteFlatHilbertOpenChart_apply, finiteFlatHilbertOpenChart_apply] at h
  have h' : ((finiteFlatHilbertOpenAmbientIso f U.ι d).inv.app (op T) (r.homEquiv a)).val =
      ((finiteFlatHilbertOpenAmbientIso f U.ι d).inv.app (op T) (r.homEquiv b)).val := h
  exact r.homEquiv.injective
    (((finiteFlatHilbertOpenAmbientIso f U.ι d).app (op T)).toEquiv.symm.injective (Subtype.ext h'))

/-- The scheme-theoretic open support locus characterizes lifts to each represented
chart, on every test scheme. -/
theorem finiteFlatHilbertOpenChart_lift_iff {T V : Over S} (g : V ⟶ T)
    (Z : (Hilb).obj (op T)) :
    (∃ a : V ⟶ H, (finiteFlatHilbertOpenChart f d U r).app (op V) a = (Hilb).map g.op Z) ↔
      Set.range g.left ⊆ (finiteFlatHilbertOpenSupport Z U : Set T.left) := by
  rw [← finiteFlatHilbertOpenSupport_iff Z U g]
  let Z' := (Hilb).map g.op Z
  let e := ((finiteFlatHilbertOpenAmbientIso f U.ι d).app (op V)).toEquiv
  constructor
  · rintro ⟨a, ha⟩
    rw [finiteFlatHilbertOpenChart_apply] at ha
    have h := (e.symm (r.homEquiv a)).property
    change (e.symm (r.homEquiv a)).val = Z' at ha
    change Set.range ((e.symm (r.homEquiv a)).val.val.subschemeι ≫ pullback.snd V.hom f)
      ⊆ Set.range U.ι at h
    rw [ha, Scheme.Opens.range_ι] at h
    exact h
  · intro h
    have hz : Z' ∈ (finiteFlatHilbertSupportedSubfunctor f U.ι d).obj (op V) := by
      change Set.range (Z'.val.subschemeι ≫ pullback.snd V.hom f) ⊆ Set.range U.ι
      rw [Scheme.Opens.range_ι]
      exact h
    let a := r.homEquiv.symm (e ⟨Z', hz⟩)
    refine ⟨a, ?_⟩
    rw [finiteFlatHilbertOpenChart_apply]
    change (e.symm (r.homEquiv a)).val = Z'
    rw [show r.homEquiv a = e ⟨Z', hz⟩ from r.homEquiv.apply_symm_apply _,
      Equiv.symm_apply_apply]

private abbrev openSupportOver (T : Over S) (V : T.left.Opens) : Over S :=
  Over.mk (V.ι ≫ T.hom)

private abbrev openSupportOverIncl (T : Over S) (V : T.left.Opens) : openSupportOver T V ⟶ T :=
  Over.homMk V.ι rfl

/-- The absolute chart, retaining the base structure map in the target point. -/
def finiteFlatHilbertOpenChartAbsolute : yoneda.obj H.left ⟶ Over.sigmaPresheaf (Hilb) :=
  yonedaEquiv.symm ⟨H.hom, (finiteFlatHilbertOpenChart f d U r).app (op H) (𝟙 H)⟩

theorem finiteFlatHilbertOpenChartAbsolute_apply {T : Over S} (a : T ⟶ H) :
    (finiteFlatHilbertOpenChartAbsolute f d U r).app (op T.left) a.left =
      ⟨T.hom, (finiteFlatHilbertOpenChart f d U r).app (op T) a⟩ := by
  change (Over.sigmaPresheaf (Hilb)).map a.left.op
    ⟨H.hom, (finiteFlatHilbertOpenChart f d U r).app (op H) (𝟙 H)⟩ = _
  have ha : (Hilb).map a.op ((finiteFlatHilbertOpenChart f d U r).app (op H) (𝟙 H)) =
      (finiteFlatHilbertOpenChart f d U r).app (op T) a := by
    rw [← NatTrans.naturality_apply]
    change (finiteFlatHilbertOpenChart f d U r).app (op T) (a ≫ 𝟙 H) = _
    rw [Category.comp_id]
  rw [Over.sigmaPresheaf_map_left_mk, ha]

/-- The absolute Hilbert chart is a representable open immersion. -/
theorem finiteFlatHilbertOpenChart_isOpenImmersion :
    IsOpenImmersion.presheaf (finiteFlatHilbertOpenChartAbsolute f d U r) := by
  apply MorphismProperty.relative.of_exists
  intro B η
  obtain ⟨z, rfl⟩ := yonedaEquiv.symm.surjective η
  change Σ k : B ⟶ S, (Hilb).obj (op (Over.mk k)) at z
  obtain ⟨s, Z⟩ := z
  let T : Over S := Over.mk s
  let V := finiteFlatHilbertOpenSupport Z U
  let j := openSupportOverIncl T V
  obtain ⟨a, ha⟩ := (finiteFlatHilbertOpenChart_lift_iff f d U r j Z).mpr (by
    change Set.range V.ι ⊆ (V : Set T.left)
    rw [Scheme.Opens.range_ι])
  refine ⟨V.toScheme, yoneda.map a.left, V.ι, ?_, inferInstance⟩
  rw [IsPullback.iff_app]
  intro A
  rw [Types.isPullback_iff]
  refine ⟨?_, fun _ _ h ↦ (cancel_mono V.ι).mp h.2, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro ℓ
    let A₀ : Over S := Over.mk (ℓ ≫ (openSupportOver T V).hom)
    let ℓ' : A₀ ⟶ openSupportOver T V := Over.homMk ℓ
    change (finiteFlatHilbertOpenChartAbsolute f d U r).app (op A₀.left) (ℓ' ≫ a).left =
      (Over.sigmaPresheaf (Hilb)).map (ℓ' ≫ j).left.op ⟨T.hom, Z⟩
    have hh : (finiteFlatHilbertOpenChart f d U r).app (op A₀) (ℓ' ≫ a) =
        (Hilb).map (ℓ' ≫ j).op Z := by
      change (finiteFlatHilbertOpenChart f d U r).app (op A₀) ((yoneda.obj H).map ℓ'.op a) = _
      rw [NatTrans.naturality_apply, ha, ← Functor.map_comp_apply, ← op_comp]
    rw [finiteFlatHilbertOpenChartAbsolute_apply, Over.sigmaPresheaf_map_left_mk, hh]
  · intro b g h
    change A.unop ⟶ B at g
    change (finiteFlatHilbertOpenChartAbsolute f d U r).app (op A.unop) b =
      (Over.sigmaPresheaf (Hilb)).map g.op ⟨T.hom, Z⟩ at h
    have hbase : b ≫ H.hom = g ≫ T.hom := congrArg Sigma.fst h
    let A₀ : Over S := Over.mk (g ≫ T.hom)
    let b' : A₀ ⟶ H := Over.homMk b hbase
    let g' : A₀ ⟶ T := Over.homMk g
    change (finiteFlatHilbertOpenChartAbsolute f d U r).app (op A₀.left) b'.left =
      (Over.sigmaPresheaf (Hilb)).map g'.left.op ⟨T.hom, Z⟩ at h
    rw [finiteFlatHilbertOpenChartAbsolute_apply, Over.sigmaPresheaf_map_left_mk] at h
    have hb : (finiteFlatHilbertOpenChart f d U r).app (op A₀) b' = (Hilb).map g'.op Z :=
      eq_of_heq (Sigma.mk.inj h).2
    have hg' : Set.range g'.left ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      exact (finiteFlatHilbertOpenChart_lift_iff f d U r g' Z).mp ⟨b', hb⟩
    let l := IsOpenImmersion.lift V.ι g'.left hg'
    have hl : l ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
    let l' : A₀ ⟶ openSupportOver T V := Over.homMk l (by
      change l ≫ (V.ι ≫ T.hom) = _
      rw [← Category.assoc, hl]
      rfl)
    have hl' : l' ≫ j = g' := Over.OverMorphism.ext hl
    refine ⟨l, ?_, hl⟩
    have hh : l' ≫ a = b' := by
      apply finiteFlatHilbertOpenChart_injective f d U r A₀
      change (finiteFlatHilbertOpenChart f d U r).app (op A₀) ((yoneda.obj H).map l'.op a) = _
      rw [NatTrans.naturality_apply, ha, hb, ← Functor.map_comp_apply, ← op_comp, hl']
    exact congrArg CommaMorphism.left hh

#print axioms finiteFlatHilbertOpenChart_lift_iff
#print axioms finiteFlatHilbertOpenChart_isOpenImmersion

end OpenCharts

noncomputable section Projective

universe u

/-- The affine-support charts represent the Hilbert functor of a separated scheme over an
affine base if every finite subset of the ambient scheme is contained in an affine open. -/
theorem isRepresentable_finiteFlatHilbert_of_affineNeighbourhoods {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f] (d : ℕ)
    (hAffine : ∀ A : Set X, A.Finite → ∃ U : X.affineOpens, A ⊆ (U.val : Set X)) :
    (finiteFlatHilbertSubfunctor f d).toFunctor.IsRepresentable := by
  classical
  let S := Spec (.of R)
  let P := (finiteFlatHilbertSubfunctor f d).toFunctor
  let G := Over.sigmaPresheaf P
  have hA (U : X.affineOpens) : ∃ H : Over S,
      Nonempty ((finiteFlatHilbertSubfunctor (U.val.ι ≫ f) d).toFunctor.RepresentableBy H) := by
    have : IsAffine U.val.toScheme := U.property
    obtain ⟨H, hH⟩ := isRepresentable_finiteFlatHilbert_of_isAffine (U.val.ι ≫ f) d
    exact ⟨H, hH⟩
  choose H hH using hA
  let r (U : X.affineOpens) := Classical.choice (hH U)
  let η (U : X.affineOpens) : yoneda.obj (H U).left ⟶ G :=
    finiteFlatHilbertOpenChartAbsolute f d U.val (r U)
  have hOpen (U : X.affineOpens) : IsOpenImmersion.presheaf (η U) :=
    finiteFlatHilbertOpenChart_isOpenImmersion f d U.val (r U)
  let : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc η) :=
    ⟨fun {B} z ↦ by
      change Σ s : B ⟶ S, P.obj (op (Over.mk s)) at z
      obtain ⟨s, Z⟩ := z
      let T : Over S := Over.mk s
      let W (U : X.affineOpens) := finiteFlatHilbertOpenSupport (T := T) Z U.val
      have hW : ⨆ U, W U = ⊤ := by
        apply top_unique
        intro t _
        let p := Z.val.subschemeι ≫ pullback.fst T.hom f
        let a := Z.val.subschemeι ≫ pullback.snd T.hom f
        have : IsFinite p := Z.property.1
        obtain ⟨U, hU⟩ := hAffine _ ((p.finite_preimage_singleton t).image a)
        apply TopologicalSpace.Opens.mem_iSup.mpr
        refine ⟨U, ?_⟩
        change t ∉ p '' (a ⁻¹' (U.val : Set X))ᶜ
        rintro ⟨z, hz, rfl⟩
        exact hz (hU ⟨z, Set.mem_singleton_iff.mpr rfl, rfl⟩)
      let 𝒰 := B.openCoverOfIsOpenCover W hW
      apply Scheme.mem_grothendieckTopology_iff.mpr
      refine ⟨𝒰, ?_⟩
      rintro C _ ⟨idx⟩
      let U : X.affineOpens := idx
      let j := openSupportOverIncl T (W U)
      obtain ⟨a, ha⟩ := (finiteFlatHilbertOpenChart_lift_iff f d U.val (r U) j Z).mpr (by
        change Set.range (W U).ι ⊆ (W U : Set T.left)
        rw [Scheme.Opens.range_ι])
      let C' := (openSupportOver T (W U)).left
      refine ⟨(Sigma.ι (fun U ↦ yoneda.obj (H U).left) U).app (op C') a.left, ?_⟩
      change (Sigma.desc η).app (op C') _ = G.map j.left.op ⟨T.hom, Z⟩
      rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
      change (finiteFlatHilbertOpenChartAbsolute f d U.val (r U)).app (op C') a.left = _
      rw [finiteFlatHilbertOpenChartAbsolute_apply, Over.sigmaPresheaf_map_left_mk, ha]⟩
  have hG : Presieve.IsSheaf Scheme.zariskiTopology G :=
    (Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)).mp
        (finiteFlatHilbert_isSheaf_zariski (f := f) (d := d))
  let F : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨G, (isSheaf_iff_isSheaf_of_type _ _).mpr hG⟩
  have hrep : G.IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable («F» := F) (f := η) hOpen
  obtain ⟨B, ⟨rG⟩⟩ := hrep
  exact (AffineHilbertComparison.representableByOverOfSigma rG).isRepresentable

/-- The actual finite flat Hilbert functor of a projective scheme over an affine base is
represented by the scheme obtained by gluing the affine-support Hilbert charts. -/
theorem isRepresentable_finiteFlatHilbert_of_isProjectiveOver {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] (d : ℕ) :
    (finiteFlatHilbertSubfunctor (X ↘ Spec (.of R)) d).toFunctor.IsRepresentable := by
  apply isRepresentable_finiteFlatHilbert_of_affineNeighbourhoods
  intro A hA
  obtain ⟨U, hU, hsub, _⟩ :=
    X.exists_isAffineOpen_superset_of_isProjectiveOver R (W := ⊤) hA (by simp)
  exact ⟨⟨U, hU⟩, hsub⟩

/-- An ambient scheme finite over a projective scheme has an actual Hilbert scheme over
the same affine base, using inverse images of the common affine neighbourhoods. -/
theorem isRepresentable_finiteFlatHilbert_of_finite_to_projective {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} [Y.Over (Spec (.of R))] [Y.IsProjectiveOver R]
    (π : X ⟶ Y) [IsFinite π] (d : ℕ) :
    (finiteFlatHilbertSubfunctor (π ≫ (Y ↘ Spec (.of R))) d).toFunctor.IsRepresentable := by
  apply isRepresentable_finiteFlatHilbert_of_affineNeighbourhoods
  intro A hA
  obtain ⟨U, hU, hsub, _⟩ :=
    Y.exists_isAffineOpen_superset_of_isProjectiveOver R (W := ⊤) (hA.image π) (by simp)
  exact ⟨⟨π ⁻¹ᵁ U, hU.preimage π⟩, fun x hx ↦ hsub ⟨x, hx, rfl⟩⟩

/-- The relative effective Cartier divisor functor of fixed degree on a smooth,
geometrically integral projective curve over an affine base is representable. -/
theorem isRepresentable_relativeEffectiveCartierDegree_of_isProjectiveOver
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
    (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of R)) d).toFunctor.IsRepresentable := by
  obtain ⟨H, ⟨r⟩⟩ := isRepresentable_finiteFlatHilbert_of_isProjectiveOver (R := R) (X := X) d
  exact (degreeDivisorRepresentableByOfHilbert (X ↘ Spec (.of R)) r).isRepresentable

/-- Degree-divisor representability also applies to a smooth geometrically integral curve
with a finite map to a projective scheme over the affine base. -/
theorem isRepresentable_relativeEffectiveCartierDegree_of_finite_to_projective
    {R : Type u} [CommRing R] {X Y : Scheme.{u}} [Y.Over (Spec (.of R))] [Y.IsProjectiveOver R]
    (π : X ⟶ Y) [IsFinite π]
    [SmoothOfRelativeDimension 1 (π ≫ (Y ↘ Spec (.of R)))]
    [GeometricallyIntegral (π ≫ (Y ↘ Spec (.of R)))] (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor (π ≫ (Y ↘ Spec (.of R))) d).toFunctor.IsRepresentable := by
  obtain ⟨H, ⟨r⟩⟩ := isRepresentable_finiteFlatHilbert_of_finite_to_projective (R := R) π d
  exact (degreeDivisorRepresentableByOfHilbert (π ≫ (Y ↘ Spec (.of R))) r).isRepresentable

#print axioms isRepresentable_finiteFlatHilbert_of_isProjectiveOver
#print axioms isRepresentable_finiteFlatHilbert_of_finite_to_projective
#print axioms isRepresentable_relativeEffectiveCartierDegree_of_isProjectiveOver
#print axioms isRepresentable_relativeEffectiveCartierDegree_of_finite_to_projective

end Projective

end GonalityDensity
