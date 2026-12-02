import DensityMordellLangGeometricallyIntegralInput
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Ordered tuples of large rational points for the Vojta step

Over a field, an open of a product can be met by a pair of rational points
from independently dense sets, even if the second set depends on the first
point. Iteration puts tuples with successive lower height bounds in every
nonempty open of a power of the scheme.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

/-- The scheme point underlying a rational section. -/
def rationalSectionValue {X : Over B} (p : U ⟶ X) : X.left :=
  p.left (IsLocalRing.closedPoint k)

private abbrev modelPair (X Y : Over B) : Over B :=
  Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)

private abbrev rationalPair {X Y : Over B} (a : U ⟶ X) (b : U ⟶ Y) :
    U ⟶ modelPair X Y :=
  Over.homMk (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm))
    (by
      change pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm) ≫
        pullback.fst X.hom Y.hom ≫ X.hom = (U).hom
      rw [pullback.lift_fst_assoc, Over.w a])

set_option backward.isDefEq.respectTransparency false in
private theorem dense_dependent_rationalPairs {X Y : Over B} [LocallyOfFinitePresentation Y.hom]
    (S : Set (U ⟶ X)) (T : (U ⟶ X) → Set (U ⟶ Y))
    (hS : Dense (rationalSectionValue '' S))
    (hT : ∀ a ∈ S, Dense (rationalSectionValue '' T a)) :
    Dense (rationalSectionValue '' {p : U ⟶ modelPair X Y |
      ∃ (a : U ⟶ X) (_ : a ∈ S) (b : U ⟶ Y) (_ : b ∈ T a), p = rationalPair a b}) := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  let q := pullback.fst X.hom Y.hom
  have hFlat : Flat Y.hom := inferInstance
  obtain ⟨x, hxV, a, ha, hax⟩ :=
    hS.inter_open_nonempty (q '' V) (q.isOpenMap _ hV) (hVne.image q)
  obtain ⟨z, hzV, hzx⟩ := hxV
  have haBase : a.left ≫ X.hom = 𝟙 B := Over.w a
  let s : Y.left ⟶ pullback X.hom Y.hom :=
    pullback.lift (Y.hom ≫ a.left) (𝟙 Y.left) (by rw [Category.assoc, haBase, Category.comp_id,
      Category.id_comp])
  have hs₁ : s ≫ q = Y.hom ≫ a.left := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd X.hom Y.hom = 𝟙 Y.left := pullback.lift_snd _ _ _
  have hRect : IsPullback (s ≫ pullback.snd X.hom Y.hom) Y.hom Y.hom
        (a.left ≫ X.hom) := by
    rw [hs₂, haBase]
    exact IsPullback.id_horiz Y.hom
  have hs : IsPullback s Y.hom q a.left := hRect.of_right hs₁
    (IsPullback.of_hasPullback X.hom Y.hom).flip
  have hzRange : z ∈ Set.range s := by
    rw [Scheme.Pullback.range_fst_of_isPullback hs]
    exact ⟨IsLocalRing.closedPoint k, hax.trans hzx.symm⟩
  obtain ⟨y, hy⟩ := hzRange
  have hVy : (s ⁻¹' V).Nonempty := by
    refine ⟨y, ?_⟩
    change s y ∈ V
    rwa [hy]
  obtain ⟨y', hy'V, b, hb, hby⟩ :=
    (hT a ha).inter_open_nonempty (s ⁻¹' V) (hV.preimage s.continuous) hVy
  have hPair : b.left ≫ s = (rationalPair a b).left := by
    apply pullback.hom_ext
    · have hbBase : b.left ≫ Y.hom = 𝟙 B := Over.w b
      change (b.left ≫ s) ≫ q = (rationalPair a b).left ≫ q
      calc
        _ = b.left ≫ s ≫ q := Category.assoc _ _ _
        _ = a.left := by
          rw [hs₁, ← Category.assoc, hbBase]
          exact Category.id_comp a.left
        _ = _ := (pullback.lift_fst a.left b.left ((Over.w a).trans (Over.w b).symm)).symm
    · calc
        _ = b.left ≫ s ≫ pullback.snd X.hom Y.hom := Category.assoc _ _ _
        _ = b.left := by rw [hs₂, Category.comp_id]
        _ = _ := (pullback.lift_snd a.left b.left ((Over.w a).trans (Over.w b).symm)).symm
  have hv : rationalSectionValue (rationalPair a b) = s y' := by
    calc
      _ = (b.left ≫ s) (IsLocalRing.closedPoint k) := by rw [hPair]; rfl
      _ = s y' := congrArg s hby
  exact ⟨_, hv ▸ hy'V, ⟨rationalPair a b, ⟨a, ha, b, hb, rfl⟩, rfl⟩⟩

/-- The recursive scheme model of the ordered power of a scheme over the ground field. -/
def orderedSchemePower (X : Over B) : ℕ → Over B
  | 0 => U
  | n + 1 => modelPair X (orderedSchemePower X n)

set_option backward.isDefEq.respectTransparency false in
private theorem orderedSchemePower_lfp (X : Over B) [LocallyOfFinitePresentation X.hom]
    (n : ℕ) : LocallyOfFinitePresentation (orderedSchemePower X n).hom := by
  induction n with
  | zero => exact inferInstanceAs (LocallyOfFinitePresentation (𝟙 B))
  | succ n ih =>
    change LocallyOfFinitePresentation
      (pullback.fst X.hom (orderedSchemePower X n).hom ≫ X.hom)
    have := ih
    infer_instance

/-- The sections of an ordered power whose coordinates exceed the first specified bound
and then exceed a bound depending on the preceding coordinate. -/
def orderedLargeSections {X : Over B} (h : (U ⟶ X) → ℝ) (next : ℝ → ℝ)
    (S : Set (U ⟶ X)) : (n : ℕ) → ℝ → Set (U ⟶ orderedSchemePower X n)
  | 0, _ => Set.univ
  | n + 1, r => {p | ∃ (a : U ⟶ X) (_ : a ∈ S) (_ : r < h a)
      (b : U ⟶ orderedSchemePower X n) (_ : b ∈ orderedLargeSections h next S n (next (h a))),
      p = rationalPair a b}

set_option backward.isDefEq.respectTransparency false in
/-- If every height tail of a collection of rational points is Zariski dense, every nonempty
open of a power contains a tuple from that collection satisfying any given successive
height thresholds. -/
theorem dense_orderedLargeSections (X : Over B) [LocallyOfFinitePresentation X.hom]
    (h : (U ⟶ X) → ℝ) (next : ℝ → ℝ) (S : Set (U ⟶ X))
    (hS : ∀ r : ℝ, Dense (rationalSectionValue '' {a ∈ S | r < h a}))
    (n : ℕ) (r : ℝ) :
    Dense (rationalSectionValue '' orderedLargeSections h next S n r) := by
  induction n generalizing r with
  | zero =>
    intro x
    apply subset_closure
    refine ⟨𝟙 U, Set.mem_univ _, ?_⟩
    change (𝟙 B : B ⟶ B) (IsLocalRing.closedPoint k) = (x : B)
    exact Subsingleton.elim _ _
  | succ n ih =>
    have := orderedSchemePower_lfp X n
    simpa only [orderedSchemePower, orderedLargeSections, Set.mem_ofPred_eq, exists_prop, and_assoc]
      using dense_dependent_rationalPairs {a ∈ S | r < h a}
        (fun a => orderedLargeSections h next S n (next (h a))) (hS r) (fun a _ => ih _)

private theorem isClosed_rationalSectionValue {X : Over B} [IsSeparated X.hom] (a : U ⟶ X) :
    IsClosed ({rationalSectionValue a} : Set X.left) := by
  have hSection : a.left ≫ X.hom = 𝟙 B := Over.w a
  let a₀ : B ⟶ X.left := a.left
  have ha₀ : IsClosedImmersion a₀ := isClosedImmersion_of_comp_eq_id X.hom a.left hSection
  have hr : Set.range a₀ = {rationalSectionValue a} := by
    apply Set.range_eq_singleton
    intro z
    exact congrArg a₀ (Subsingleton.elim z (IsLocalRing.closedPoint k))
  rw [← hr]
  exact a₀.isClosedEmbedding.isClosed_range

private theorem finite_rationalSectionValue_isClosed {X : Over B} [IsSeparated X.hom]
    {S : Set (U ⟶ X)} (hS : S.Finite) : IsClosed (rationalSectionValue '' S) := by
  classical
  let := hS.fintype
  rw [show rationalSectionValue '' S =
      ⋃ a : S, ({rationalSectionValue a.val} : Set X.left) by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, ha, hx.symm⟩, fun ⟨a, ha, hx⟩ => ⟨a, ha, hx.symm⟩⟩]
  exact isClosed_iUnion_of_finite (fun a : S => isClosed_rationalSectionValue a.val)

private theorem not_univ_subset_finite_rationalSectionValues {X : Over B}
    [IsSeparated X.hom] [IrreducibleSpace X.left] [Nontrivial X.left]
    {S : Set (U ⟶ X)} (hS : S.Finite) :
    ¬ Set.univ ⊆ rationalSectionValue '' S := by
  classical
  let F := hS.toFinset.image (fun a => ({rationalSectionValue a} : Set X.left))
  have hClosed : ∀ W ∈ F, IsClosed W := by
    intro W hW
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hW
    exact isClosed_rationalSectionValue a
  intro hAll
  have hCover : Set.univ ⊆ ⋃₀ (F : Set (Set X.left)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hAll hx
    exact Set.mem_sUnion_of_mem rfl (Finset.mem_image.mpr ⟨a, hS.mem_toFinset.mpr ha, rfl⟩)
  obtain ⟨W, hW, hUW⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X.left) F hClosed hCover
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hW
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X.left
  exact hxy ((hUW (Set.mem_univ x)).trans (hUW (Set.mem_univ y)).symm)

/-- In a nontrivial irreducible separated scheme, deleting the finitely many rational points
below a height threshold preserves Zariski density. -/
theorem dense_rationalHeight_tail {X : Over B} [IsSeparated X.hom] [IrreducibleSpace X.left]
    [Nontrivial X.left] (h : (U ⟶ X) → ℝ) (S : Set (U ⟶ X))
    (hS : Dense (rationalSectionValue '' S))
    (hFinite : ∀ r : ℝ, {a ∈ S | h a ≤ r}.Finite) (r : ℝ) :
    Dense (rationalSectionValue '' {a ∈ S | r < h a}) := by
  let A := rationalSectionValue '' {a ∈ S | h a ≤ r}
  let T := rationalSectionValue '' {a ∈ S | r < h a}
  have hA : IsClosed A := finite_rationalSectionValue_isClosed (hFinite r)
  have hContain : rationalSectionValue '' S ⊆ A ∪ closure T := by
    rintro _ ⟨a, ha, rfl⟩
    rcases le_or_gt (h a) r with hle | hgt
    · exact Or.inl ⟨a, ⟨ha, hle⟩, rfl⟩
    · exact Or.inr (subset_closure ⟨a, ⟨ha, hgt⟩, rfl⟩)
  have hCover : Set.univ ⊆ A ∪ closure T := by
    rw [← hS.closure_eq]
    exact closure_minimal hContain (hA.union isClosed_closure)
  have hIrr := (IrreducibleSpace.isIrreducible_univ X.left).isPreirreducible
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hIrr A (closure T)
    hA isClosed_closure hCover with h | h
  · exact False.elim (not_univ_subset_finite_rationalSectionValues (hFinite r) h)
  · exact fun x => h (Set.mem_univ x)

private theorem dense_some_finite_cover {Z : Type*} [TopologicalSpace Z] [IrreducibleSpace Z]
    {ι : Type*} [Fintype ι] {S : ι → Set Z} (h : Dense (⋃ j, S j)) :
    ∃ j, Dense (S j) := by
  classical
  let C := fun j => closure (S j)
  let F := Finset.univ.image C
  have hClosed : ∀ W ∈ F, IsClosed W := by
    intro W hW
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hW
    exact isClosed_closure
  have hCover : Set.univ ⊆ ⋃₀ (F : Set (Set Z)) := by
    rw [← h.closure_eq, closure_iUnion_of_finite]
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_sUnion_of_mem hj (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  obtain ⟨W, hW, hDW⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ Z) F hClosed hCover
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hW
  exact ⟨j, fun x => hDW (Set.mem_univ x)⟩

/-- The topological and Northcott part of a Vojta non-density argument.
A finite cover by collections admitting a gap on an open in a power of the scheme
precludes a dense set of rational points. -/
theorem not_dense_rationalSectionCollection_of_ordered_gap (X : Over B)
    [LocallyOfFinitePresentation X.hom] [IsSeparated X.hom] [IrreducibleSpace X.left]
    [Nontrivial X.left] {ι : Type*} [Fintype ι] (h : (U ⟶ X) → ℝ)
    (S : Set (U ⟶ X)) (C : ι → Set (U ⟶ X))
    (hCover : S ⊆ ⋃ i, C i)
    (hFinite : ∀ r : ℝ, {a ∈ S | h a ≤ r}.Finite)
    (hGap : ∀ i, ∃ (n : ℕ) (r : ℝ) (next : ℝ → ℝ) (V : Set (orderedSchemePower X n).left),
      IsOpen V ∧ V.Nonempty ∧
        Disjoint V (rationalSectionValue '' orderedLargeSections h next (S ∩ C i) n r)) :
    ¬ Dense (rationalSectionValue '' S) := by
  intro hDense
  have hDenseCover : Dense (⋃ i, rationalSectionValue '' (S ∩ C i)) := by
    apply hDense.mono
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover ha)
    exact Set.mem_iUnion.mpr ⟨i, ⟨a, ⟨ha, hi⟩, rfl⟩⟩
  obtain ⟨i, hi⟩ := dense_some_finite_cover hDenseCover
  obtain ⟨n, r, next, V, hV, hVne, hDisjoint⟩ := hGap i
  have hTail (b : ℝ) : Dense (rationalSectionValue '' {a ∈ S ∩ C i | b < h a}) :=
    dense_rationalHeight_tail h (S ∩ C i) hi (fun t => (hFinite t).subset
      (fun _ ha => ⟨ha.1.1, ha.2⟩)) b
  obtain ⟨x, hxV, hxTuple⟩ :=
    (dense_orderedLargeSections X h next (S ∩ C i) hTail n r).inter_open_nonempty V hV hVne
  exact Set.disjoint_left.mp hDisjoint hxV hxTuple

/-- Height, a finite cone cover, and the open gaps needed for arithmetic non-density. -/
structure RationalOrderedHeightGap (X : Over B) where
  height : (U ⟶ X) → ℝ
  finiteSublevel : ∀ r : ℝ, {a : U ⟶ X | height a ≤ r}.Finite
  coneCount : ℕ
  cone : Fin coneCount → Set (U ⟶ X)
  cover : (⋃ i, cone i) = Set.univ
  gap : ∀ i, ∃ (n : ℕ) (r : ℝ) (next : ℝ → ℝ) (V : Set (orderedSchemePower X n).left),
    IsOpen V ∧ V.Nonempty ∧
      Disjoint V (rationalSectionValue '' orderedLargeSections height next (cone i) n r)

set_option backward.isDefEq.respectTransparency false in
/-- The diophantine gap data imply failure of density for the entire rational point set. -/
theorem RationalOrderedHeightGap.not_dense_rationalPointSet {X : Over B}
    [LocallyOfFinitePresentation X.hom] [IsSeparated X.hom] [IrreducibleSpace X.left]
    [Nontrivial X.left] (G : RationalOrderedHeightGap X) :
    ¬ Dense (rationalPointSet X) := by
  have hEq : rationalPointSet X = rationalSectionValue '' Set.univ := by
    rw [Set.image_univ]
    rfl
  rw [hEq]
  apply not_dense_rationalSectionCollection_of_ordered_gap X G.height Set.univ G.cone
  · rw [G.cover]
  · intro r
    simpa only [Set.mem_univ, true_and] using G.finiteSublevel r
  · intro i
    simpa only [Set.univ_inter] using G.gap i

/-- Compactness turns uniform local direction gaps into a finite cone cover. -/
theorem RationalOrderedHeightGap.of_compact_directions {X : Over B}
    {E : Type*} [MetricSpace E] (D : Set E) (hD : IsCompact D) (ε : ℝ) (hε : 0 < ε)
    (direction : (U ⟶ X) → E) (hDirection : ∀ a, direction a ∈ D)
    (height : (U ⟶ X) → ℝ) (hFinite : ∀ r : ℝ, {a : U ⟶ X | height a ≤ r}.Finite)
    (hGap : ∀ z : D, ∃ (n : ℕ) (r : ℝ) (next : ℝ → ℝ)
      (V : Set (orderedSchemePower X n).left), IsOpen V ∧ V.Nonempty ∧
        Disjoint V (rationalSectionValue '' orderedLargeSections height next
          {a | direction a ∈ Metric.ball (z : E) ε} n r)) :
    Nonempty (RationalOrderedHeightGap X) := by
  classical
  let b : D → Set E := fun z => Metric.ball (z : E) ε
  have hBall : D ⊆ ⋃ z, b z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hε⟩
  obtain ⟨T, hT⟩ := hD.elim_finite_subcover b (fun _ => Metric.isOpen_ball) hBall
  let e : Fin (Fintype.card (↑T : Set D)) ≃ (↑T : Set D) := (Fintype.equivFin _).symm
  let C : Fin (Fintype.card (↑T : Set D)) → Set (U ⟶ X) :=
    fun i => {a | direction a ∈ b (e i).val}
  refine ⟨⟨height, hFinite, Fintype.card (↑T : Set D), C, ?_, fun i => hGap (e i).val⟩⟩
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hT (hDirection a))
  obtain ⟨hzT, hzball⟩ := Set.mem_iUnion.mp hz
  let zT : (↑T : Set D) := ⟨z, hzT⟩
  refine Set.mem_iUnion.mpr ⟨e.symm zT, ?_⟩
  change direction a ∈ b (e (e.symm zT)).val
  rwa [e.apply_symm_apply]

end
end GonalityDensity

#print axioms GonalityDensity.dense_orderedLargeSections

#print axioms GonalityDensity.dense_rationalHeight_tail
#print axioms GonalityDensity.not_dense_rationalSectionCollection_of_ordered_gap

#print axioms GonalityDensity.RationalOrderedHeightGap.not_dense_rationalPointSet

#print axioms GonalityDensity.RationalOrderedHeightGap.of_compact_directions
