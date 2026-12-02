import DensityPicardChartLiftDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# The open-lift condition descends from fppf tests

An open description of the lift locus on each member of an fppf cover gives
an open description on the original test. The lift is effective on all further
schemes, including those that are nonreduced or non-Noetherian.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme

namespace GonalityDensity

noncomputable section

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- Two points with the same image admit a common nonempty field test. -/
theorem exists_test_over_two_points {S : Scheme.{u}} {V Q T : Over S}
    (p : V ⟶ T) (q : Q ⟶ T) {x : V.left} {y : Q.left} (h : p.left x = q.left y) :
    ∃ (B : Over S) (l : B ⟶ V) (r : B ⟶ Q) (_t : B.left),
      l ≫ p = r ≫ q ∧ (∀ a : B.left, l.left a = x) ∧ ∀ a : B.left, r.left a = y := by
  let Z := pullback p.left q.left
  have hZ : IsPullback (pullback.fst p.left q.left) (pullback.snd p.left q.left) p.left q.left :=
    IsPullback.of_hasPullback _ _
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.exists_preimage_of_isPullback hZ x y h
  let c := Z.fromSpecResidueField z
  let l₀ := c ≫ pullback.fst p.left q.left
  let r₀ := c ≫ pullback.snd p.left q.left
  let B : Over S := Over.mk (l₀ ≫ V.hom)
  let l : B ⟶ V := Over.homMk l₀ rfl
  have h₀ : l₀ ≫ p.left = r₀ ≫ q.left := by
    simp only [l₀, r₀, Category.assoc, pullback.condition]
  let r : B ⟶ Q := Over.homMk r₀ (by
    change r₀ ≫ Q.hom = l₀ ≫ V.hom
    rw [← Over.w q, ← Over.w p, ← Category.assoc, ← Category.assoc, h₀])
  obtain ⟨t⟩ : Nonempty (Spec (Z.residueField z)) := inferInstance
  refine ⟨B, l, r, t, Over.OverMorphism.ext h₀, ?_, ?_⟩
  · intro a
    change l₀ a = x
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hz₁
  · intro a
    change r₀ a = y
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hz₂

section General

variable {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ Type w}
  (hP : Presieve.IsSheaf (Scheme.fppfTopology.over S) P)
  {H T : Over S} (e : P.obj (op H))
  (hm : ∀ A : Over S, Function.Injective (fun a : A ⟶ H ↦ P.map a.op e))

include hP hm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The open-lift condition for a represented subfunctor of an fppf sheaf
descends along a jointly surjective fppf family. -/
theorem exists_open_chart_lift_of_fppf_family
    (z : P.obj (op T)) {ι : Type u} {V : ι → Over S} (p : ∀ i, V i ⟶ T)
    [∀ i, Flat (p i).left] [∀ i, LocallyOfFinitePresentation (p i).left]
    (hsurj : ∀ x : T.left, ∃ i, x ∈ Set.range (p i).left)
    (U : ∀ i, (V i).left.Opens)
    (hU : ∀ i {A : Over S} (g : A ⟶ V i),
      (∃ a : A ⟶ H, P.map a.op e = P.map (g ≫ p i).op z) ↔
        Set.range g.left ⊆ (U i : Set (V i).left)) :
    ∃ W : T.left.Opens, ∀ {A : Over S} (g : A ⟶ T),
      (∃ a : A ⟶ H, P.map a.op e = P.map g.op z) ↔ Set.range g.left ⊆ (W : Set T.left) := by
  let W₀ : Set T.left := ⋃ i, (p i).left '' (U i : Set (V i).left)
  let W : T.left.Opens := ⟨W₀, isOpen_iUnion fun i ↦
    (p i).left.isOpenMap _ (U i).isOpen⟩
  have htest {A B : Over S} (a : A ⟶ H) {g : A ⟶ T}
      (ha : P.map a.op e = P.map g.op z) (b : B ⟶ A) :
      P.map (b ≫ a).op e = P.map (b ≫ g).op z := by
    rw [op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply, ha]
  have hW (i : ι) (x : (V i).left) : (p i).left x ∈ W₀ ↔ x ∈ U i := by
    constructor
    · intro hx
      obtain ⟨j, y, hy, hyx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨B, l, r, t, h, hl, hr⟩ :=
        exists_test_over_two_points (p i) (p j) hyx.symm
      obtain ⟨c, hc⟩ := (hU j r).mpr (by
        rintro _ ⟨b, rfl⟩
        rwa [hr b])
      have hx' := (hU i l).mp ⟨c, h.symm ▸ hc⟩ ⟨t, rfl⟩
      rwa [hl t] at hx'
    · intro hx
      exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  have hcover : Sieve.ofArrows V p ∈ (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    exact (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr
      ⟨hsurj, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  refine ⟨W, fun {A} g ↦ ?_⟩
  constructor
  · rintro ⟨a, ha⟩ _ ⟨u, rfl⟩
    obtain ⟨i, y, hy⟩ := hsurj (g.left u)
    obtain ⟨B, l, r, t, h, hl, hr⟩ := exists_test_over_two_points g (p i) hy.symm
    have hh : P.map (l ≫ a).op e = P.map (r ≫ p i).op z := h ▸ htest a ha l
    have hmem := (hU i r).mp ⟨_, hh⟩ ⟨t, rfl⟩
    rw [hr t] at hmem
    change g.left u ∈ W₀
    rw [← hy]
    exact (hW i y).mpr hmem
  · intro hg
    let Q := (Sieve.ofArrows V p).pullback g
    have hQ : Q ∈ (Scheme.fppfTopology.over S) A :=
      (Scheme.fppfTopology.over S).pullback_stable g hcover
    obtain ⟨a, ha, _⟩ := existsUnique_chart_lift_of_covering_sieve hP e hm
      (P.map g.op z) hQ (by
        intro B l hl
        obtain ⟨i, r, hr⟩ := Sieve.ofArrows.exists hl
        have hmem : Set.range r.left ⊆ (U i : Set (V i).left) := by
          rintro _ ⟨b, rfl⟩
          apply (hW i (r.left b)).mp
          have hb : (p i).left (r.left b) = g.left (l.left b) :=
            congrArg (fun m : B ⟶ T ↦ m.left b) hr.symm
          rw [hb]
          exact hg ⟨l.left b, rfl⟩
        obtain ⟨a, ha⟩ := (hU i r).mpr hmem
        refine ⟨a, ?_⟩
        rw [← Functor.map_comp_apply, ← op_comp, hr]
        exact ha)
    exact ⟨a, ha⟩

end General

#print axioms exists_open_chart_lift_of_fppf_family

end
end GonalityDensity
