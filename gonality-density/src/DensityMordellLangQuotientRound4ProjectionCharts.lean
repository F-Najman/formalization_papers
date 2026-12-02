import DensityMordellLangQuotientRound4QuotientProjection

/-!
# The quotient projection restricts to its represented open charts
-/

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace GonalityDensity

noncomputable section

universe u

variable {B : Scheme.{u}} {R X P : Over B} (p₁ p₂ : R ⟶ X)
  (r : (relationQuotientPresheaf p₁ p₂).RepresentableBy P)

local notation "𝒫" => relationQuotientPresheaf p₁ p₂
local notation "classOf" => relationQuotientClass p₁ p₂
local notation "πq" => relationQuotientProjection p₁ p₂ r

set_option backward.isDefEq.respectTransparency false in
/-- A represented open lift locus identifies a chart with an open subscheme
of the representing scheme. -/
theorem isOpenImmersion_relationQuotient_chart
    {Q : Over B} (c : (𝒫).obj (op Q))
    (hm : ∀ T : Over B, Function.Injective (fun b : T ⟶ Q ↦ (𝒫).map b.op c))
    (hOpen : ∃ W : P.left.Opens, ∀ {T : Over B} (g : T ⟶ P),
      (∃ b : T ⟶ Q, (𝒫).map b.op c = (𝒫).map g.op (r.homEquiv (𝟙 P))) ↔
        Set.range g.left ⊆ (W : Set P.left)) : IsOpenImmersion (r.homEquiv.symm c).left := by
  obtain ⟨W, hW⟩ := hOpen
  let P' := Over.mk (W.ι ≫ P.hom)
  let j : P' ⟶ P := Over.homMk W.ι rfl
  let e := r.homEquiv.symm c
  have he : r.homEquiv e = c := Equiv.apply_symm_apply _ _
  have hc {T : Over B} (a : T ⟶ Q) (b : T ⟶ P) :
      (𝒫).map a.op c = (𝒫).map b.op (r.homEquiv (𝟙 P)) ↔ a ≫ e = b := by
    rw [← r.homEquiv_eq b, ← he, ← r.homEquiv_comp]
    exact r.homEquiv.injective.eq_iff
  have hRange : Set.range e.left ⊆ Set.range W.ι := by
    rw [W.range_ι]
    exact (hW e).mp ⟨𝟙 Q, (hc _ _).mpr (Category.id_comp _)⟩
  obtain ⟨g, hg⟩ := (hW j).mpr (by change Set.range W.ι ⊆ _; rw [W.range_ι])
  have hge : g ≫ e = j := (hc _ _).mp hg
  let b₀ := IsOpenImmersion.lift W.ι e.left hRange
  have hb₀ : b₀ ≫ W.ι = e.left := IsOpenImmersion.lift_fac _ _ _
  let b : Q ⟶ P' := Over.homMk b₀ (by
    change b₀ ≫ W.ι ≫ P.hom = Q.hom
    rw [← Category.assoc, hb₀, Over.w e])
  have hbe : b ≫ j = e := Over.OverMorphism.ext hb₀
  have hbg : b ≫ g = 𝟙 Q := by
    apply hm Q
    change (𝒫).map (b ≫ g).op c = (𝒫).map (𝟙 Q).op c
    have h : (b ≫ g) ≫ e = e := by rw [Category.assoc, hge, hbe]
    rw [(hc _ _).mpr h, ← r.homEquiv_eq e, he, op_id]
    exact (ConcreteCategory.congr_hom ((𝒫).map_id (op Q)) c).symm
  have hgb : g ≫ b = 𝟙 P' := by
    apply Over.OverMorphism.ext
    have h := congrArg Over.Hom.left (show (g ≫ b) ≫ j = j by
      rw [Category.assoc, hbe, hge])
    exact (cancel_mono W.ι).mp (h.trans (Category.id_comp _).symm)
  let iso : Q ≅ P' := ⟨b, g, hbg, hgb⟩
  have : IsIso b₀ := inferInstanceAs (IsIso ((Over.forget B).mapIso iso).hom)
  change IsOpenImmersion e.left
  rw [← hb₀]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A quotient chart is exactly the base change of the represented quotient
projection by the chart's open immersion. -/
theorem isPullback_relationQuotient_chart
    {U Q : Over B} (j : U ⟶ X) [IsOpenImmersion j.left] (d : U ⟶ Q)
    (c : (𝒫).obj (op Q)) (hd : (𝒫).map d.op c = classOf j)
    (hm : ∀ T : Over B, Function.Injective (fun b : T ⟶ Q ↦ (𝒫).map b.op c))
    (ha : ∀ {T : Over B} (a : T ⟶ X),
      (∃ b : T ⟶ Q, (𝒫).map b.op c = classOf a) ↔ Set.range a.left ⊆ Set.range j.left) :
    IsPullback j d πq (r.homEquiv.symm c) := by
  let e := r.homEquiv.symm c
  have he : r.homEquiv e = c := Equiv.apply_symm_apply _ _
  have hComm : j ≫ πq = d ≫ e := by
    apply r.homEquiv.injective
    rw [relationQuotientProjection_homEquiv, r.homEquiv_comp, he, hd]
  refine IsPullback.of_isLimit' ⟨hComm⟩ ?_
  have hC (s : PullbackCone (πq) e) : (𝒫).map s.snd.op c = classOf s.fst := by
    rw [← he, ← r.homEquiv_comp, ← s.condition, relationQuotientProjection_homEquiv]
  let f (s : PullbackCone (πq) e) := IsOpenImmersion.lift j.left s.fst.left
    ((ha s.fst).mp ⟨s.snd, hC s⟩)
  have hf (s : PullbackCone (πq) e) : f s ≫ j.left = s.fst.left := IsOpenImmersion.lift_fac _ _ _
  let l (s : PullbackCone (πq) e) : s.pt ⟶ U := Over.homMk (f s) (by rw [← j.w, ← Category.assoc, hf, s.fst.w])
  have hl (s : PullbackCone (πq) e) : l s ≫ j = s.fst := Over.OverMorphism.ext (hf s)
  refine PullbackCone.IsLimit.mk _ l hl ?_ ?_
  · intro s
    apply hm s.pt
    change (𝒫).map (l s ≫ d).op c = (𝒫).map s.snd.op c
    rw [op_comp, Functor.map_comp_apply, hd, relationQuotientClass_map, hl, hC]
  · intro s n hn _
    apply Over.OverMorphism.ext
    exact (cancel_mono j.left).mp (congrArg Over.Hom.left (hn.trans (hl s).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Any target-local property of all chart projections holds for the
represented quotient projection when the chart source opens cover. -/
theorem property_relationQuotientProjection_of_covering_charts
    (M : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget M]
    {ι : Type u} {U Q : ι → Over B} (j : ∀ i, U i ⟶ X) (d : ∀ i, U i ⟶ Q i)
    (c : ∀ i, (𝒫).obj (op (Q i)))
    (hOpen : ∀ i, IsOpenImmersion (r.homEquiv.symm (c i)).left)
    (hPB : ∀ i, IsPullback (j i) (d i) (πq) (r.homEquiv.symm (c i)))
    (hProperty : ∀ i, M (d i).left)
    (hCover : ∀ x : X.left, ∃ i, x ∈ Set.range (j i).left) : M (πq).left := by
  let e (i : ι) := r.homEquiv.symm (c i)
  let _ := surjective_relationQuotientProjection p₁ p₂ r
  let W (i : ι) := ((e i).left).opensRange (H := hOpen i)
  have hTop : (⨆ i, W i) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := (πq).left.surjective y
    obtain ⟨i, x', rfl⟩ := hCover x
    exact Opens.mem_iSup.mpr ⟨i, ⟨(d i).left x',
      (congrArg (fun f : U i ⟶ P ↦ f.left x') (hPB i).w).symm⟩⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top W hTop fun i ↦ ?_
  have := hOpen i
  have cart : IsPullback (j i).left (d i).left (πq).left (e i).left :=
    (hPB i).map (Over.forget B)
  let e₁ : Arrow.mk (d i).left ≅ Arrow.mk (pullback.snd (πq).left (e i).left) :=
    Arrow.isoMk cart.isoPullback (Iso.refl _) (by
      change cart.isoPullback.hom ≫ pullback.snd (πq).left (e i).left = (d i).left ≫ 𝟙 _
      rw [Category.comp_id, cart.isoPullback_hom_snd])
  exact (M.arrow_mk_iso_iff (morphismRestrictOpensRange (πq).left (e i).left ≪≫ e₁.symm)).mpr
    (hProperty i)

#print axioms isOpenImmersion_relationQuotient_chart
#print axioms isPullback_relationQuotient_chart
#print axioms property_relationQuotientProjection_of_covering_charts

end
end GonalityDensity
