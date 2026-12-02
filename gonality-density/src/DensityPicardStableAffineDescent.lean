import DensityPicardProperChartCoverage
import DensityPicardChartOpenDescent
import TauCeti.AlgebraicGeometry.Descent.Open
import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
import TauCeti.AlgebraicGeometry.Descent.Representable
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Fppf descent using stable affine or quasi-affine opens

For an fppf sheaf represented after a faithfully flat cover, an affine
open of the representative invariant under the canonical descent datum
defines an affine open chart of the sheaf downstairs.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u w

variable {S S' : Scheme.{u}} {p : S' ⟶ S}
  {F : (Over S)ᵒᵖ ⥤ Type w} {X : Over S'}
  (e : ((Over.map p).op ⋙ F).RepresentableBy X)
  (U : X.left.Opens)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionsEquiv_range_subset_iff_of_isStable
    (hU : e.descentDatum.IsStable U) {T : Over S}
    (a b : T.left ⟶ S') (ha : a ≫ p = T.hom) (hb : b ≫ p = T.hom)
    (z : F.obj (op T)) :
    Set.range (e.sectionsEquiv a ha z).left ⊆ (U : Set X.left) ↔
      Set.range (e.sectionsEquiv b hb z).left ⊆ (U : Set X.left) := by
  let r := (e.sectionsEquiv a ha z).left
  let s := (e.sectionsEquiv b hb z).left
  let k : T.left ⟶ pullback p (X.hom ≫ p) := pullback.lift a s (by simp [s, ha, hb])
  have h₁ : k ≫ e.descentDatum.act = r := e.lift_act_descentDatum a b ha hb z
  have h₂ : k ≫ pullback.snd p (X.hom ≫ p) = s := pullback.lift_snd _ _ _
  rw [Set.range_subset_iff, Set.range_subset_iff]
  apply forall_congr' fun t ↦ ?_
  change r t ∈ U ↔ s t ∈ U
  rw [← h₁, ← h₂, Hom.comp_apply, Hom.comp_apply]
  exact DescentDatum.isStable_iff.mp hU (k t)

set_option backward.isDefEq.respectTransparency false in
private def stableOpenSubfunctor : Subfunctor F where
  obj T := {z | ∀ (B : Over S) (g : B ⟶ T.unop) (a : B.left ⟶ S')
      (ha : a ≫ p = B.hom),
    Set.range (e.sectionsEquiv a ha (F.map g.op z)).left ⊆ (U : Set X.left)}
  map v z hz := by
    change ∀ (B : Over S) (g : B ⟶ _) (a : B.left ⟶ S') (ha : a ≫ p = B.hom),
      Set.range (e.sectionsEquiv a ha (F.map g.op (F.map v z))).left ⊆ (U : Set X.left)
    intro B g a ha
    rw [← Functor.map_comp_apply]
    exact hz B (g ≫ v.unop) a ha

set_option backward.isDefEq.respectTransparency false in
private theorem mem_stableOpenSubfunctor_iff
    (hU : e.descentDatum.IsStable U) {T : Over S} (a : T.left ⟶ S')
    (ha : a ≫ p = T.hom) (z : F.obj (op T)) :
    z ∈ (stableOpenSubfunctor e U).obj (op T) ↔
      Set.range (e.sectionsEquiv a ha z).left ⊆ (U : Set X.left) := by
  constructor
  · intro hz
    simpa using hz T (𝟙 T) a ha
  · intro hz B g b hb
    have hga : (g.left ≫ a) ≫ p = B.hom := by
      rw [Category.assoc, ha, Over.w g]
    apply (sectionsEquiv_range_subset_iff_of_isStable e U hU (g.left ≫ a) b
      hga hb (F.map g.op z)).mp
    rw [Functor.RepresentableBy.sectionsEquiv_map (e := e) g a ha]
    rintro _ ⟨x, rfl⟩
    exact hz ⟨g.left x, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_preimage_of_fppf_covering_sieve
    {T : Over S} {Q : Sieve T} (hQ : Q ∈ (Scheme.fppfTopology.over S) T)
    (t : T.left) : ∃ (V : Over S) (g : V ⟶ T), Q g ∧ t ∈ Set.range g.left := by
  rw [GrothendieckTopology.mem_over_iff] at hQ
  have : Scheme.fppfPrecoverage.HasIsos := ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩
  change Sieve.overEquiv T Q ∈ Scheme.fppfPrecoverage.toGrothendieck T.left at hQ
  obtain ⟨R, hR, hle⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hQ
  obtain ⟨_, _, hg, ht⟩ := hR.1 t
  cases hg with
  | @of V g hg =>
    exact ⟨Over.mk (g ≫ T.hom), Over.homMk g, (Sieve.overEquiv_iff Q g).mp (hle V g hg), ht⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isSheaf_stableOpenSubfunctor
    (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F) :
    Presieve.IsSheaf (Scheme.fppfTopology.over S) (stableOpenSubfunctor e U).toFunctor := by
  apply ((stableOpenSubfunctor e U).isSheaf_iff hF).mpr
  intro T z hT B g a ha
  let Q := ((stableOpenSubfunctor e U).sieveOfSection z).pullback g
  have hQ : Q ∈ (Scheme.fppfTopology.over S) B :=
    (Scheme.fppfTopology.over S).pullback_stable g hT
  rintro _ ⟨t, rfl⟩
  obtain ⟨V, k, hk, v, hv⟩ := exists_preimage_of_fppf_covering_sieve hQ t
  have hz : F.map (k ≫ g).op z ∈ (stableOpenSubfunctor e U).obj (op V) := hk
  have h := hz V (𝟙 V) (k.left ≫ a) (by simp [ha])
  have hI : F.map (𝟙 V).op (F.map (k ≫ g).op z) = F.map (k ≫ g).op z := by simp
  rw [hI, op_comp, Functor.map_comp_apply,
    Functor.RepresentableBy.sectionsEquiv_map (e := e) k a ha] at h
  exact hv ▸ h ⟨v, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sectionsEquiv_of_overMap_left {T : Over S'}
    (z : F.obj (op ((Over.map p).obj T))) :
    (e.sectionsEquiv T.hom rfl z).left = (e.homEquiv.symm z).left := by
  let i : Over.mk T.hom ⟶ T := Over.homMk (𝟙 T.left) (Category.id_comp _)
  have hi : (Over.mapMkIso (Z := (Over.map p).obj T) T.hom rfl).hom = (Over.map p).map i := by
    apply Over.OverMorphism.ext
    simp [i]
  change (e.homEquiv.symm (F.map (Over.mapMkIso (Z := (Over.map p).obj T) T.hom rfl).hom.op z)).left = _
  rw [hi]
  change (e.homEquiv.symm (((Over.map p).op ⋙ F).map i.op z)).left = _
  have he := e.comp_homEquiv_symm z i
  rw [← he]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private def stableOpenRestrictionRepresentableBy
    (hU : e.descentDatum.IsStable U) :
    ((Over.map p).op ⋙ (stableOpenSubfunctor e U).toFunctor).RepresentableBy
      (Over.mk (U.ι ≫ X.hom)) where
  homEquiv {T} := by
    let X' : Over S' := Over.mk (U.ι ≫ X.hom)
    let j : X' ⟶ X := Over.homMk U.ι rfl
    have hr {z : F.obj (op ((Over.map p).obj T))} :
        z ∈ (stableOpenSubfunctor e U).obj (op ((Over.map p).obj T)) ↔
          Set.range (e.homEquiv.symm z).left ⊆ (U : Set X.left) := by
      rw [mem_stableOpenSubfunctor_iff e U hU T.hom rfl z, sectionsEquiv_of_overMap_left e]
      rfl
    refine Equiv.ofBijective (fun a : T ⟶ X' ↦ ⟨e.homEquiv (a ≫ j), hr.mpr ?_⟩) ?_
    · rw [Equiv.symm_apply_apply, ← U.range_ι]
      rintro _ ⟨t, rfl⟩
      exact ⟨a.left t, rfl⟩
    constructor
    · intro a b hab
      have he := e.homEquiv.injective (congrArg Subtype.val hab)
      apply Over.OverMorphism.ext
      exact (cancel_mono U.ι).mp (congrArg Over.Hom.left he)
    · intro z
      let g := e.homEquiv.symm z.val
      have h : Set.range g.left ⊆ Set.range U.ι := U.range_ι.symm ▸ hr.mp z.prop
      let b := IsOpenImmersion.lift U.ι g.left h
      have hb : b ≫ U.ι = g.left := IsOpenImmersion.lift_fac _ _ _
      let a : T ⟶ X' := Over.homMk b (by
        change b ≫ U.ι ≫ X.hom = T.hom
        rw [← Category.assoc, hb, Over.w g])
      have ha : a ≫ j = g := Over.OverMorphism.ext hb
      refine ⟨a, Subtype.ext ?_⟩
      change e.homEquiv (a ≫ j) = z.val
      rw [ha, Equiv.apply_symm_apply]
  homEquiv_comp a b := by
    apply Subtype.ext
    exact (congrArg e.homEquiv (Category.assoc a b _)).trans (e.homEquiv_comp _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem chart_lift_iff_mem_stableOpenSubfunctor {H : Over S}
    (r : (stableOpenSubfunctor e U).toFunctor.RepresentableBy H) {T : Over S}
    (z : F.obj (op T)) :
    (∃ a : T ⟶ H, F.map a.op (r.homEquiv (𝟙 H)).val = z) ↔
      z ∈ (stableOpenSubfunctor e U).obj (op T) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ((stableOpenSubfunctor e U).toFunctor.map a.op (r.homEquiv (𝟙 H))).prop
  · intro hz
    refine ⟨r.homEquiv.symm ⟨z, hz⟩, ?_⟩
    exact (congrArg Subtype.val (r.homEquiv_eq _)).symm.trans
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _))

variable [Surjective p] [Flat p] [LocallyOfFinitePresentation p]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem stableOpenSubfunctor_has_open_lift
    (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F)
    (hU : e.descentDatum.IsStable U) {H : Over S}
    (r : (stableOpenSubfunctor e U).toFunctor.RepresentableBy H)
    (T : Over S) (z : F.obj (op T)) :
    ∃ W : T.left.Opens, ∀ {A : Over S} (g : A ⟶ T),
      (∃ a : A ⟶ H, F.map a.op (r.homEquiv (𝟙 H)).val = F.map g.op z) ↔
        Set.range g.left ⊆ (W : Set T.left) := by
  let V' := (Over.pullback p).obj T
  let V : PUnit.{u+1} → Over S := fun _ ↦ (Over.map p).obj V'
  let c : ∀ i, V i ⟶ T := fun _ ↦ (Over.mapPullbackAdj p).counit.app T
  have hf : ∀ i, Flat (c i).left := fun _ ↦ inferInstanceAs (Flat (pullback.fst T.hom p))
  have hp : ∀ i, LocallyOfFinitePresentation (c i).left :=
    fun _ ↦ inferInstanceAs (LocallyOfFinitePresentation (pullback.fst T.hom p))
  let w := (e.sectionsEquiv V'.hom rfl (F.map (c PUnit.unit).op z)).left
  let W : ∀ i, (V i).left.Opens := fun _ ↦ w ⁻¹ᵁ U
  refine @exists_open_chart_lift_of_fppf_family S F hF H T _ ?_ z _ V c hf hp ?_ W ?_
  · intro A a b hab
    apply r.homEquiv.injective
    apply Subtype.ext
    exact (congrArg Subtype.val (r.homEquiv_eq a)).trans
      (hab.trans (congrArg Subtype.val (r.homEquiv_eq b)).symm)
  · intro t
    exact ⟨PUnit.unit, (pullback.fst T.hom p).surjective t⟩
  · intro i A g
    cases i
    rw [chart_lift_iff_mem_stableOpenSubfunctor e U r]
    have hga : (g.left ≫ V'.hom) ≫ p = A.hom := by
      rw [Category.assoc]
      exact Over.w g
    rw [op_comp, Functor.map_comp_apply,
      mem_stableOpenSubfunctor_iff e U hU (g.left ≫ V'.hom) hga,
      Functor.RepresentableBy.sectionsEquiv_map (e := e) g V'.hom rfl]
    change Set.range (g.left ≫ w) ⊆ (U : Set X.left) ↔
      Set.range g.left ⊆ (W PUnit.unit : Set (V PUnit.unit).left)
    simp [W, Set.range_subset_iff]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
private theorem isRepresentable_of_fppf_stableOpenCover
    (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F)
    {ι : Type u} (V : ι → X.left.Opens)
    (hV : ∀ i, e.descentDatum.IsStable (V i))
    (hRep : ∀ i, ∃ H : Over S,
      Nonempty ((stableOpenSubfunctor e (V i)).toFunctor.RepresentableBy H))
    (hcover : ∀ x : X.left, ∃ i, x ∈ V i) :
    F.IsRepresentable := by
  classical
  choose H r using hRep
  let a (i : ι) := ((r i).some.homEquiv (𝟙 (H i))).val
  have hZ : Presieve.IsSheaf (Scheme.zariskiTopology.over S) F :=
    Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono
      (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) S) hF
  refine isRepresentable_over_of_open_scheme_charts_geometric a hZ ?_ ?_ ?_
  · intro i T x y h
    apply (r i).some.homEquiv.injective
    apply Subtype.ext
    exact (congrArg Subtype.val ((r i).some.homEquiv_eq x)).trans
      (h.trans (congrArg Subtype.val ((r i).some.homEquiv_eq y)).symm)
  · intro i T z
    exact stableOpenSubfunctor_has_open_lift e (V i) hF (hV i) (r i).some T z
  · intro K _ _ s z
    have : LocallyOfFiniteType p := inferInstance
    obtain ⟨b, hb⟩ := (p.exists_comp_eq_iff_mem_range s).mpr (p.surjective _)
    let x := (e.sectionsEquiv (Z := Over.mk s) b hb z).left
    obtain ⟨i, hi⟩ := hcover (x (default : Spec (.of K)))
    refine ⟨i, (chart_lift_iff_mem_stableOpenSubfunctor e (V i) (r i).some z).mpr ?_⟩
    apply (mem_stableOpenSubfunctor_iff e (V i) (hV i) b hb z).mpr
    rintro _ ⟨t, rfl⟩
    change x (t : Spec (.of K)) ∈ V i
    rw [@Subsingleton.elim (Spec (.of K)) inferInstance t default]
    exact hi

variable [QuasiCompact p]

set_option backward.isDefEq.respectTransparency false in
/-- A relative fppf sheaf descends to a scheme if its representative
over a faithfully flat cover admits an invariant affine-open cover. -/
theorem isRepresentable_of_fppf_stableAffineCover
    (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F)
    {ι : Type u} (V : ι → X.left.Opens)
    (hV : ∀ i, e.descentDatum.IsStable (V i))
    (hAff : ∀ i, IsAffineHom ((V i).ι ≫ X.hom))
    (hcover : ∀ x : X.left, ∃ i, x ∈ V i) :
    F.IsRepresentable := by
  refine isRepresentable_of_fppf_stableOpenCover e hF V hV (fun i ↦ ?_) hcover
  let G : Sheaf (Scheme.fppfTopology.over S) (Type w) :=
    ⟨(stableOpenSubfunctor e (V i)).toFunctor, (isSheaf_iff_isSheaf_of_type _ _).mpr
      (isSheaf_stableOpenSubfunctor e (V i) hF)⟩
  let X' : Over S' := Over.mk ((V i).ι ≫ X.hom)
  have : IsAffineHom X'.hom := hAff i
  obtain ⟨H, _, r⟩ := p.exists_isAffineHom_nonempty_representableBy G
    (stableOpenRestrictionRepresentableBy e (V i) (hV i))
  exact ⟨H, r⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
omit [QuasiCompact p] in
/-- An invariant quasi-affine cover also makes the descent datum
effective when both bases are affine. -/
theorem isRepresentable_of_fppf_stableQuasiAffineCover [IsAffine S] [IsAffine S']
    (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F)
    {ι : Type u} (V : ι → X.left.Opens)
    (hV : ∀ i, e.descentDatum.IsStable (V i))
    (hAff : ∀ i, (V i).toScheme.IsQuasiAffine)
    (hcover : ∀ x : X.left, ∃ i, x ∈ V i) :
    F.IsRepresentable := by
  refine isRepresentable_of_fppf_stableOpenCover e hF V hV (fun i ↦ ?_) hcover
  let X' : Over S' := Over.mk ((V i).ι ≫ X.hom)
  have : X'.left.IsQuasiAffine := hAff i
  let r := stableOpenRestrictionRepresentableBy e (V i) (hV i)
  obtain ⟨H, _, h, hIso⟩ := r.descentDatum.exists_isQuasiAffine_baseChange_hom_isIso
  have hG := isSheaf_stableOpenSubfunctor e (V i) hF
  exact ⟨H, ⟨r.descend (fun T ↦ hG.isSheafFor _
    (p.generate_singleton_counit_mem_fppfTopology_over T)) h⟩⟩

#print axioms isRepresentable_of_fppf_stableAffineCover
#print axioms isRepresentable_of_fppf_stableQuasiAffineCover

end
end GonalityDensity
