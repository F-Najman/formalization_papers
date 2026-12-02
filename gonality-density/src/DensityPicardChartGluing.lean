import Mathlib.AlgebraicGeometry.Sites.Representability
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Gluing open charts of the relative fppf Picard functor

A small family of represented open charts can cover the actual relative Picard
sheaf despite the latter's larger value universe. Section values are small
because each is determined by its chart lifts on an open cover.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u w

section Absolute

variable {G : Scheme.{u}ᵒᵖ ⥤ Type w} {ι : Type u} {H : ι → Scheme.{u}}
    (e : ∀ i, G.obj (op (H i)))

private def ChartCode (T : Scheme.{u}) : Type u :=
  ∀ _ : T, Σ U : T.Opens, Σ i : ι, U.toScheme ⟶ H i

private def GoodCode {T : Scheme.{u}} (z : G.obj (op T)) (a : ChartCode (H := H) T) : Prop :=
  ∀ x, x ∈ (a x).1 ∧ G.map (a x).1.ι.op z = G.map (a x).2.2.op (e (a x).2.1)

private theorem chartCodes_cover {T : Scheme.{u}} {z : G.obj (op T)}
    {a : ChartCode (H := H) T} (h : GoodCode e z a) : (⨆ x, (a x).1) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, (h x).1⟩

private theorem small_values_of_open_chart_cover
    (hG : Presieve.IsSheaf Scheme.zariskiTopology G)
    (hcover : ∀ (T : Scheme.{u}) (z : G.obj (op T)) (x : T),
      ∃ (U : T.Opens) (i : ι) (g : U.toScheme ⟶ H i),
        x ∈ U ∧ G.map U.ι.op z = G.map g.op (e i))
    (T : Scheme.{u}) : Small.{u} (G.obj (op T)) := by
  classical
  let D := {a : G.obj (op T) × ChartCode (H := H) T // GoodCode e a.1 a.2}
  have hsmall : Small.{u} D := small_of_injective
    (f := fun a : D ↦ a.val.2) (by
      intro a b hab
      rcases a with ⟨⟨a, ca⟩, ha⟩
      rcases b with ⟨⟨b, cb⟩, hb⟩
      change ca = cb at hab
      subst cb
      suffices a = b by cases this; rfl
      let cover := T.openCoverOfIsOpenCover (fun x ↦ (ca x).1) (chartCodes_cover e ha)
      apply ((hG.isSheafFor _ cover.mem_grothendieckTopology).isSeparatedFor).ext
      rintro V g ⟨x⟩
      exact (ha x).2.trans (hb x).2.symm)
  exact small_of_surjective (f := fun a : D ↦ a.val.1) (by
    intro z
    choose U i g hmem heq using hcover T z
    exact ⟨⟨⟨z, fun x ↦ ⟨U x, i x, g x⟩⟩, fun x ↦ ⟨hmem x, heq x⟩⟩, rfl⟩)

private def shrinkPresheaf [∀ T, Small.{u} (G.obj T)] : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Shrink (G.obj T)
  map {T U} g := ↾fun a ↦ equivShrink (G.obj U) (G.map g ((equivShrink (G.obj T)).symm a))
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro a
    simp
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro a
    simp

private theorem shrinkPresheaf_map [∀ T, Small.{u} (G.obj T)] {T U : Scheme.{u}ᵒᵖ}
    (g : T ⟶ U) (z : G.obj T) :
    (shrinkPresheaf (G := G)).map g (equivShrink (G.obj T) z) =
      equivShrink (G.obj U) (G.map g z) := by
  change equivShrink (G.obj U) (G.map g ((equivShrink (G.obj T)).symm
    (equivShrink (G.obj T) z))) = _
  rw [Equiv.symm_apply_apply]

private theorem isOpenImmersion_presheaf_of_open_lift
    {P : Scheme.{u}ᵒᵖ ⥤ Type u} {Y : Scheme.{u}} (c : P.obj (op Y))
    (hmono : ∀ (T : Scheme.{u}), Function.Injective (fun g : T ⟶ Y ↦ P.map g.op c))
    (hopen : ∀ (T : Scheme.{u}) (z : P.obj (op T)), ∃ U : T.Opens,
      ∀ {V : Scheme.{u}} (g : V ⟶ T),
        (∃ h : V ⟶ Y, P.map h.op c = P.map g.op z) ↔ Set.range g ⊆ (U : Set T)) :
    IsOpenImmersion.presheaf (yonedaEquiv.symm c) := by
  apply MorphismProperty.relative.of_exists
  intro T η
  obtain ⟨z, rfl⟩ := yonedaEquiv.symm.surjective η
  obtain ⟨U, hU⟩ := hopen T z
  obtain ⟨g, hg⟩ := (hU U.ι).mpr (by rw [U.range_ι])
  refine ⟨U.toScheme, yoneda.map g, U.ι, ?_, inferInstance⟩
  rw [IsPullback.iff_app]
  intro A
  rw [Types.isPullback_iff]
  refine ⟨?_, fun _ _ h ↦ (cancel_mono U.ι).mp h.2, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro a
    change P.map (a ≫ g).op c = P.map (a ≫ U.ι).op z
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hg]
  · intro h v hh
    change P.map h.op c = P.map v.op z at hh
    have hv := (hU v).mp ⟨h, hh⟩
    rw [← U.range_ι] at hv
    let l := IsOpenImmersion.lift U.ι v hv
    have hl : l ≫ U.ι = v := IsOpenImmersion.lift_fac _ _ _
    refine ⟨l, ?_, hl⟩
    change l ≫ g = h
    apply hmono _
    change P.map (l ≫ g).op c = P.map h.op c
    rw [op_comp, Functor.map_comp_apply, hg, ← Functor.map_comp_apply, ← op_comp, hl, hh]

/-- A Zariski sheaf with a small family of open scheme charts is representable, even when
its values are in a larger universe than the hom types of the scheme category. -/
theorem isRepresentable_of_open_scheme_charts
    (hG : Presieve.IsSheaf Scheme.zariskiTopology G)
    (hmono : ∀ i (T : Scheme.{u}), Function.Injective (fun g : T ⟶ H i ↦ G.map g.op (e i)))
    (hopen : ∀ i (T : Scheme.{u}) (z : G.obj (op T)), ∃ U : T.Opens,
      ∀ {V : Scheme.{u}} (g : V ⟶ T),
        (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op z) ↔ Set.range g ⊆ (U : Set T))
    (hcover : ∀ (T : Scheme.{u}) (z : G.obj (op T)) (x : T),
      ∃ (U : T.Opens) (i : ι) (g : U.toScheme ⟶ H i),
        x ∈ U ∧ G.map U.ι.op z = G.map g.op (e i)) :
    G.IsRepresentable := by
  classical
  let _ : ∀ T : Scheme.{u}ᵒᵖ, Small.{u} (G.obj T) :=
    fun T ↦ small_values_of_open_chart_cover e hG hcover T.unop
  let P := shrinkPresheaf (G := G)
  let E (T : Scheme.{u}ᵒᵖ) : G.obj T ≃ P.obj T := equivShrink (G.obj T)
  have hE {T U : Scheme.{u}ᵒᵖ} (g : T ⟶ U) (x : G.obj T) :
      P.map g (E T x) = E U (G.map g x) := shrinkPresheaf_map g x
  have hP : Presieve.IsSheaf Scheme.zariskiTopology P :=
    Presieve.isSheaf_of_nat_equiv (fun {T} ↦ E (op T)) (fun {_ _} g x ↦ (hE g.op x).symm) hG
  let c (i : ι) : P.obj (op (H i)) := E _ (e i)
  let chart (i : ι) : yoneda.obj (H i) ⟶ P := yonedaEquiv.symm (c i)
  have hchart (i : ι) : IsOpenImmersion.presheaf (chart i) := by
    apply isOpenImmersion_presheaf_of_open_lift
    · intro T g h hgh
      apply hmono i T
      apply (E (op T)).injective
      simpa only [c, hE] using hgh
    · intro T z
      obtain ⟨y, rfl⟩ := (E (op T)).surjective z
      obtain ⟨U, hU⟩ := hopen i T y
      exact ⟨U, fun g ↦ by simpa only [c, hE, Equiv.apply_eq_iff_eq] using hU g⟩
  let _ : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc chart) :=
    ⟨fun {T} z ↦ by
      obtain ⟨y, rfl⟩ := (E (op T)).surjective z
      choose U i g hx hcompat using hcover T y
      have hU : (⨆ x, U x) = ⊤ := by
        apply top_unique
        intro x _
        exact Opens.mem_iSup.mpr ⟨x, hx x⟩
      let 𝒰 := T.openCoverOfIsOpenCover U hU
      apply Scheme.mem_grothendieckTopology_iff.mpr
      refine ⟨𝒰, ?_⟩
      rintro V _ ⟨x⟩
      refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (H i)) (i x)).app (op ((U x).toScheme)) (g x), ?_⟩
      change (Sigma.desc chart).app (op ((U x).toScheme)) _ = P.map (U x).ι.op (E _ y)
      rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
      change P.map (g x).op (E _ (e (i x))) = _
      rw [hE, hE]
      exact congrArg (E _) (hcompat (x : T)).symm⟩
  let F : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨P, (isSheaf_iff_isSheaf_of_type _ _).mpr hP⟩
  obtain ⟨Y, ⟨r⟩⟩ : P.IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable (F := F) (f := chart) hchart
  refine ⟨Y, ⟨{
    homEquiv := fun {T} ↦ r.homEquiv.trans (E (op T)).symm
    homEquiv_comp := ?_ }⟩⟩
  intro T U g h
  apply (E _).injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, ← hE, r.homEquiv_comp]

end Absolute

section Over

variable {S Y : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ Type w}

private theorem sigmaRepresentable_homEquiv_left
    (r : (Over.sigmaPresheaf G).RepresentableBy Y) {T : Over S}
    (g : T ⟶ Over.mk (r.homEquiv (𝟙 Y)).1) :
    r.homEquiv g.left = ⟨T.hom, G.map g.op (r.homEquiv (𝟙 Y)).2⟩ := by
  rw [r.homEquiv_eq]
  exact Over.sigmaPresheaf_map_left_mk g _

private def representableByOverOfSigma
    (r : (Over.sigmaPresheaf G).RepresentableBy Y) :
    G.RepresentableBy (Over.mk (r.homEquiv (𝟙 Y)).1) where
  homEquiv {T} := Equiv.ofBijective (fun g ↦ G.map g.op (r.homEquiv (𝟙 Y)).2) (by
    constructor
    · intro a b h
      apply Over.OverMorphism.ext
      apply r.homEquiv.injective
      change G.map a.op (r.homEquiv (𝟙 Y)).2 = G.map b.op (r.homEquiv (𝟙 Y)).2 at h
      rw [sigmaRepresentable_homEquiv_left, sigmaRepresentable_homEquiv_left]
      exact congrArg (Sigma.mk T.hom) h
    · intro Z
      let z : (Over.sigmaPresheaf G).obj (op T.left) := ⟨T.hom, Z⟩
      let a := r.homEquiv.symm z
      have ha : r.homEquiv a = z := r.homEquiv.apply_symm_apply z
      have hbase : a ≫ (r.homEquiv (𝟙 Y)).1 = T.hom :=
        congrArg Sigma.fst ((r.homEquiv_eq a).symm.trans ha)
      let b : T ⟶ Over.mk (r.homEquiv (𝟙 Y)).1 := Over.homMk a hbase
      have hpair := (sigmaRepresentable_homEquiv_left r b).symm.trans ha
      exact ⟨b, eq_of_heq (Sigma.mk.inj hpair).2⟩)
  homEquiv_comp g h := by
    change G.map (g ≫ h).op _ = G.map g.op (G.map h.op _)
    rw [op_comp, Functor.map_comp_apply]

variable {ι : Type u} {H : ι → Over S} (e : ∀ i, G.obj (op (H i)))

private abbrev chartOpenTest (T : Over S) (U : T.left.Opens) : Over S :=
  Over.mk (U.ι ≫ T.hom)

private abbrev chartOpenIncl (T : Over S) (U : T.left.Opens) : chartOpenTest T U ⟶ T :=
  Over.homMk U.ι rfl

/-- A sheaf on schemes over a base is representable if a small family of schemes over
the base gives a jointly covering collection of open charts. The openness hypothesis
must detect lifts on arbitrary test schemes. -/
theorem isRepresentable_over_of_open_scheme_charts
    (hG : Presieve.IsSheaf (Scheme.zariskiTopology.over S) G)
    (hmono : ∀ i (T : Over S), Function.Injective (fun g : T ⟶ H i ↦ G.map g.op (e i)))
    (hopen : ∀ i (T : Over S) (z : G.obj (op T)), ∃ U : T.left.Opens,
      ∀ {V : Over S} (g : V ⟶ T),
        (∃ h : V ⟶ H i, G.map h.op (e i) = G.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left))
    (hcover : ∀ (T : Over S) (z : G.obj (op T)) (x : T.left),
      ∃ (U : T.left.Opens) (i : ι) (g : chartOpenTest T U ⟶ H i),
        x ∈ U ∧ G.map (chartOpenIncl T U).op z = G.map g.op (e i)) :
    G.IsRepresentable := by
  let P := Over.sigmaPresheaf G
  let c (i : ι) : P.obj (op (H i).left) := ⟨(H i).hom, e i⟩
  have hP : Presieve.IsSheaf Scheme.zariskiTopology P :=
    (Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)).mp hG
  suffices h : P.IsRepresentable by
    obtain ⟨Y, ⟨r⟩⟩ := h
    exact (representableByOverOfSigma r).isRepresentable
  apply isRepresentable_of_open_scheme_charts c hP
  · intro i T f g hfg
    have hb : f ≫ (H i).hom = g ≫ (H i).hom := congrArg Sigma.fst hfg
    let Z := Over.mk (f ≫ (H i).hom)
    let a : Z ⟶ H i := Over.homMk f rfl
    let b : Z ⟶ H i := Over.homMk g hb.symm
    change P.map a.left.op ⟨(H i).hom, e i⟩ = P.map b.left.op ⟨(H i).hom, e i⟩ at hfg
    rw [Over.sigmaPresheaf_map_left_mk, Over.sigmaPresheaf_map_left_mk] at hfg
    exact congrArg Over.Hom.left (hmono i Z (eq_of_heq (Sigma.mk.inj hfg).2))
  · intro i T z
    obtain ⟨s, z⟩ := z
    let T₀ := Over.mk s
    obtain ⟨U, hU⟩ := hopen i T₀ z
    refine ⟨U, fun {V} g ↦ ?_⟩
    let V₀ := Over.mk (g ≫ s)
    let g₀ : V₀ ⟶ T₀ := Over.homMk g rfl
    constructor
    · rintro ⟨h, hh⟩
      have hh' : h ≫ (H i).hom = g ≫ s := congrArg Sigma.fst hh
      let h₀ : V₀ ⟶ H i := Over.homMk h hh'
      change P.map h₀.left.op ⟨(H i).hom, e i⟩ = P.map g₀.left.op ⟨T₀.hom, z⟩ at hh
      rw [Over.sigmaPresheaf_map_left_mk, Over.sigmaPresheaf_map_left_mk] at hh
      exact (hU g₀).mp ⟨h₀, eq_of_heq (Sigma.mk.inj hh).2⟩
    · intro hg
      obtain ⟨h, hh⟩ := (hU g₀).mpr hg
      refine ⟨h.left, ?_⟩
      change P.map h.left.op ⟨(H i).hom, e i⟩ = P.map g₀.left.op ⟨T₀.hom, z⟩
      rw [Over.sigmaPresheaf_map_left_mk, Over.sigmaPresheaf_map_left_mk, hh]
  · intro T z x
    obtain ⟨s, z⟩ := z
    let T₀ := Over.mk s
    obtain ⟨U, i, a, hx, ha⟩ := hcover T₀ z x
    let j := chartOpenIncl T₀ U
    refine ⟨U, i, a.left, hx, ?_⟩
    change P.map j.left.op ⟨T₀.hom, z⟩ = P.map a.left.op ⟨(H i).hom, e i⟩
    rw [Over.sigmaPresheaf_map_left_mk, Over.sigmaPresheaf_map_left_mk, ha]

end Over

section Picard

variable {S X : Scheme.{u}} (f : X ⟶ S)

local notation "Pic" => relativePicardFppfSheaf f

/-- Open scheme charts for the actual relative fppf Picard functor give its Picard
scheme. The chart lifts are tested on all schemes over the base. -/
theorem hasPicardScheme_of_open_charts {ι : Type u} {H : ι → Over S}
    (e : ∀ i, (Pic).obj.obj (op (H i)))
    (hmono : ∀ i (T : Over S), Function.Injective (fun g : T ⟶ H i ↦ (Pic).obj.map g.op (e i)))
    (hopen : ∀ i (T : Over S) (z : (Pic).obj.obj (op T)), ∃ U : T.left.Opens,
      ∀ {V : Over S} (g : V ⟶ T),
        (∃ h : V ⟶ H i, (Pic).obj.map h.op (e i) = (Pic).obj.map g.op z) ↔
          Set.range g.left ⊆ (U : Set T.left))
    (hcover : ∀ (T : Over S) (z : (Pic).obj.obj (op T)) (x : T.left),
      ∃ (U : T.left.Opens) (i : ι) (g : Over.mk (U.ι ≫ T.hom) ⟶ H i),
        x ∈ U ∧ (Pic).obj.map (chartOpenIncl T U).op z = (Pic).obj.map g.op (e i)) :
    HasPicardScheme f := by
  apply isRepresentable_over_of_open_scheme_charts (G := (Pic).obj ⋙ forget AddCommGrpCat) e
    _ hmono hopen hcover
  apply Presieve.isSheaf_of_le _ ?_ ((Pic).isSheaf_obj_comp (forget AddCommGrpCat))
  intro T R hR
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  exact Scheme.zariskiTopology_le_fppfTopology _ hR

#print axioms isRepresentable_of_open_scheme_charts
#print axioms isRepresentable_over_of_open_scheme_charts
#print axioms hasPicardScheme_of_open_charts

end Picard

end

end GonalityDensity
