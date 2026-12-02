import DensityMordellLangQuotientRound4QuotientSheafTests
import DensityMordellLangAbelianImage
import DensityPicardChartOpenDescent

/-!
# Represented open charts of a quotient sheaf
-/

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open CartesianMonoidalCategory MonoidalCategory
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u w

variable {B : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Base change of an fppf surjection in the category of schemes over a base. -/
theorem fppf_pullback_fst_over {X Y T : Over B} (f : T ⟶ X) (q : Y ⟶ X)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left] :
    Flat (pullback.fst f q).left ∧ Surjective (pullback.fst f q).left ∧
      LocallyOfFinitePresentation (pullback.fst f q).left := by
  have h := ((IsPullback.of_hasPullback f q).map (Over.forget B)).flip
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) h (show Flat q.left from inferInstance),
    MorphismProperty.of_isPullback (P := @Surjective) h (show Surjective q.left from inferInstance),
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h
      (show LocallyOfFinitePresentation q.left from inferInstance)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The fppf sheaf condition over the base, on a single fppf surjection. -/
theorem isSheafFor_fppf_singleton_over {P : (Over B)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (Scheme.fppfTopology.over B) P) {X Y : Over B}
    (q : X ⟶ Y) [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left] :
    Presieve.IsSheafFor P (Presieve.singleton q) := by
  apply hP.isSheafFor
  rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  rw [Presieve.ofArrows_pUnit]
  exact q.left.singleton_mem_fppfPrecoverage

section Chart

variable {R X U Q : Over B} (p₁ p₂ : R ⟶ X) (hR : IsEquivalenceRelation p₁ p₂)
  (j : U ⟶ X) [IsOpenImmersion j.left] (q : U ⟶ Q)
  [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]

local notation "𝒫" => relationQuotientPresheaf p₁ p₂
local notation "classOf" => relationQuotientClass p₁ p₂

include hR in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A schematic quotient of a saturated open gives a represented open chart
of the actual big fppf quotient. The formula applies to arbitrary test schemes. -/
theorem exists_quotient_openChart_of_fppf_classifier
    (hClass : ∀ {T : Over B} (a b : T ⟶ U), a ≫ q = b ≫ q ↔
      Rel.ofPairHom p₁ p₂ T (a ≫ j) (b ≫ j))
    (hSat : ∀ {T : Over B} (a b : T ⟶ X), Rel.ofPairHom p₁ p₂ T a b →
      Set.range a.left ⊆ Set.range j.left → Set.range b.left ⊆ Set.range j.left) :
    ∃ c : (𝒫).obj (op Q), (𝒫).map q.op c = classOf j ∧
      (∀ T : Over B, Function.Injective (fun b : T ⟶ Q ↦ (𝒫).map b.op c)) ∧
      (∀ {T : Over B} (a : T ⟶ X),
        (∃ b : T ⟶ Q, (𝒫).map b.op c = classOf a) ↔ Set.range a.left ⊆ Set.range j.left) ∧
      (∀ (T : Over B) (z : (𝒫).obj (op T)), ∃ W : T.left.Opens,
        ∀ {V : Over B} (f : V ⟶ T), (∃ b : V ⟶ Q, (𝒫).map b.op c = (𝒫).map f.op z) ↔
          Set.range f.left ⊆ (W : Set T.left)) := by
  have hSheaf : Presieve.IsSheaf (Scheme.fppfTopology.over B) 𝒫 :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (schemeRelationQuotientSheaf p₁ p₂).property
  have hCompat {T : Over B} (a b : T ⟶ U) (h : a ≫ q = b ≫ q) :
      (𝒫).map a.op (classOf j) = (𝒫).map b.op (classOf j) := by
    rw [relationQuotientClass_map, relationQuotientClass_map]
    exact (relationQuotientClass_eq_iff p₁ p₂ hR _ _).mpr ((hClass a b).mp h)
  obtain ⟨c, hc, _⟩ := Presieve.isSheafFor_singleton.mp
    (isSheafFor_fppf_singleton_over hSheaf q) (classOf j) (fun a b ↦ hCompat a b)
  have hApply {T : Over B} (b : T ⟶ U) : (𝒫).map (b ≫ q).op c = classOf (b ≫ j) := by
    rw [op_comp, Functor.map_comp_apply, hc, relationQuotientClass_map]
  have hMono (T : Over B) : Function.Injective (fun b : T ⟶ Q ↦ (𝒫).map b.op c) := by
    intro a b h
    change (𝒫).map a.op c = (𝒫).map b.op c at h
    have : Flat (q ⊗ₘ q).left := morphismProperty_tensorHom_left @Flat q q inferInstance inferInstance
    have : Surjective (q ⊗ₘ q).left := morphismProperty_tensorHom_left @Surjective q q inferInstance inferInstance
    have : LocallyOfFinitePresentation (q ⊗ₘ q).left :=
      morphismProperty_tensorHom_left @LocallyOfFinitePresentation q q inferInstance inferInstance
    let e := pullback.fst (lift a b) (q ⊗ₘ q)
    let g := pullback.snd (lift a b) (q ⊗ₘ q)
    let l := g ≫ fst U U
    let r := g ≫ snd U U
    have ⟨heF, heS, heP⟩ := fppf_pullback_fst_over (lift a b) (q ⊗ₘ q)
    have : Epi e.left := inferInstanceAs (Epi (pullback.fst (lift a b) (q ⊗ₘ q)).left)
    have ha : e ≫ a = l ≫ q := by
      simpa only [e, l, g, Category.assoc, lift_fst, tensorHom_fst] using
        congrArg (· ≫ fst Q Q) (pullback.condition (f := lift a b) (g := q ⊗ₘ q))
    have hb : e ≫ b = r ≫ q := by
      simpa only [e, r, g, Category.assoc, lift_snd, tensorHom_snd] using
        congrArg (· ≫ snd Q Q) (pullback.condition (f := lift a b) (g := q ⊗ₘ q))
    have hEq : classOf (l ≫ j) = classOf (r ≫ j) := by
      rw [← hApply, ← hApply, ← ha, ← hb, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h]
    have heq : e ≫ a = e ≫ b := by
      rw [ha, hb]
      exact (hClass l r).mpr ((relationQuotientClass_eq_iff p₁ p₂ hR _ _).mp hEq)
    exact Over.OverMorphism.ext ((cancel_epi e.left).mp (congrArg Over.Hom.left heq))
  have hOpenActual {T : Over B} (a : T ⟶ X) :
      (∃ b : T ⟶ Q, (𝒫).map b.op c = classOf a) ↔ Set.range a.left ⊆ Set.range j.left := by
    constructor
    · rintro ⟨b, hb⟩
      let e := pullback.fst b q
      let l := pullback.snd b q
      have ⟨_, he, _⟩ := fppf_pullback_fst_over b q
      have hEq : classOf (l ≫ j) = classOf (e ≫ a) := by
        rw [← hApply, ← pullback.condition (f := b) (g := q), op_comp, Functor.map_comp_apply,
          hb, relationQuotientClass_map]
      have hRelation := (relationQuotientClass_eq_iff p₁ p₂ hR _ _).mp hEq
      have hRange : Set.range (e ≫ a).left ⊆ Set.range j.left :=
        hSat (l ≫ j) (e ≫ a) hRelation (by rintro _ ⟨x, rfl⟩; exact ⟨l.left x, rfl⟩)
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := (pullback.fst b q).left.surjective x
      exact hRange ⟨y, rfl⟩
    · intro ha
      let bLeft := IsOpenImmersion.lift j.left a.left ha
      have hb : bLeft ≫ j.left = a.left := IsOpenImmersion.lift_fac _ _ _
      let b : T ⟶ U := Over.homMk bLeft (by rw [← j.w, ← Category.assoc, hb, a.w])
      have hab : b ≫ j = a := Over.OverMorphism.ext hb
      exact ⟨b ≫ q, (hApply b).trans (congrArg classOf hab)⟩
  refine ⟨c, hc, hMono, hOpenActual, fun T z ↦ ?_⟩
  obtain ⟨ι, V, f, a, hfFlat, hfLFP, hfSurj, ha⟩ := exists_fppf_representatives_of_relationQuotient p₁ p₂ z
  have : ∀ i, Flat (f i).left := hfFlat
  have : ∀ i, LocallyOfFinitePresentation (f i).left := hfLFP
  let W (i : ι) := (a i).left ⁻¹ᵁ j.left.opensRange
  refine exists_open_chart_lift_of_fppf_family hSheaf c hMono z f hfSurj W ?_
  intro i V₀ g
  have hZ : (𝒫).map (g ≫ f i).op z = classOf (g ≫ a i) := by
    rw [op_comp, Functor.map_comp_apply, ← ha, relationQuotientClass_map]
  rw [hZ, hOpenActual]
  change Set.range (g.left ≫ (a i).left) ⊆ Set.range j.left ↔
    Set.range g.left ⊆ ((a i).left ⁻¹ᵁ j.left.opensRange : Set (V i).left)
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact h ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact h ⟨x, rfl⟩

#print axioms fppf_pullback_fst_over
#print axioms isSheafFor_fppf_singleton_over
#print axioms exists_quotient_openChart_of_fppf_classifier

end Chart
end
end GonalityDensity
