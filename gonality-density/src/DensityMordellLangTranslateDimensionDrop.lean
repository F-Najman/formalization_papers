import DensityMordellLangStabilizer
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.Topology.NoetherianSpace.Decomposition
import Mathlib.Order.SuccPred.ENat

/-!
# Dimension drop for intersections of translates

This is the geometric selection in Rémond's generically finite
difference map argument. A rational translate avoids containing each
of the positive-dimensional components of a prescribed closed set.
-/

open CategoryTheory Limits AlgebraicGeometry Set Topology TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] (J : AbelianVariety k)

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "Jpt" => (𝟙_ (Over B) ⟶ G)

omit [IsAlgClosed k] in
private theorem translation_apply_evaluate_comm (a b : Jpt) :
    (leftTranslation a).hom.left (evaluateSection b) =
      (leftTranslation b).hom.left (evaluateSection a) := by
  rw [← evaluateSection_comp, ← evaluateSection_comp]
  simp
  exact congrArg evaluateSection (mul_comm a b)

/-- For an irreducible closed locus with finite stabilizer, one rational
point simultaneously avoids the one-sided translation conditions from
a finite family of infinite closed subsets. -/
theorem exists_point_avoiding_translate_containment
    (Y : Set J.toScheme) (hY : IsClosed Y) (hIrr : IsIrreducible Y)
    (hStab : (translationStabilizerLocus J Y).Finite)
    {κ : Type*} [Finite κ] (C : κ → Set J.toScheme)
    (hC : ∀ i, IsClosed (C i)) (hInf : ∀ i, (C i).Infinite) :
    ∃ y : Jpt, evaluateSection y ∈ Y ∧
      ∀ i, ¬ C i ⊆ (leftTranslation y).hom.left ⁻¹' Y := by
  let W (i : κ) : Set J.toScheme :=
    ⋂ c : {s : Jpt // evaluateSection s ∈ C i}, (leftTranslation c.val).hom.left ⁻¹' Y
  have hW (i : κ) : IsClosed (W i) :=
    isClosed_iInter fun c => hY.preimage (leftTranslation c.val).hom.left.continuous
  have hProper (i : κ) : ¬ Y ⊆ W i := by
    intro h
    have hKey : C i ∩ rationalPointSet G ⊆ translationStabilizerLocus J Y := by
      rintro _ ⟨hc, c, rfl⟩
      have hSubset : rationalTranslate J c Y ⊆ Y := by
        rintro _ ⟨y, hy, rfl⟩
        exact mem_iInter.mp (h hy) ⟨c, hc⟩
      have hEqual := rationalTranslate_eq_of_subset_of_isClosed J Y hY c hSubset
      exact (eval_mem_translationStabilizerLocus_iff J Y hY
        (closure_inter_rationalPointSet_eq_of_isAlgClosed J Y hY) c).mpr hEqual
    have hSub := closure_minimal hKey (isClosed_translationStabilizerLocus J Y hY)
    rw [closure_inter_rationalPointSet_eq_of_isAlgClosed J (C i) (hC i)] at hSub
    exact (hInf i) (hStab.subset hSub)
  let V : Set J.toScheme := (⋃ i, W i)ᶜ
  have hV : IsOpen V := (isClosed_iUnion_of_finite hW).isOpen_compl
  have hExist : (Y ∩ V).Nonempty := by
    by_contra hEmpty
    have hCover : Y ⊆ ⋃ i, W i := by
      intro x hx
      by_contra hne
      exact hEmpty ⟨x, hx, hne⟩
    obtain ⟨i, hi⟩ := hIrr.exists_subset_of_subset_iUnion hW hCover
    exact hProper i hi
  obtain ⟨x, hxY, hxV⟩ := hExist
  have hx : x ∈ closure (Y ∩ rationalPointSet G) := by
    rwa [closure_inter_rationalPointSet_eq_of_isAlgClosed J Y hY]
  obtain ⟨_, hyV, hyY, y, rfl⟩ := mem_closure_iff.mp hx V hV hxV
  refine ⟨y, hyY, fun i hi => hyV (mem_iUnion.mpr ⟨i, ?_⟩)⟩
  apply mem_iInter.mpr
  intro c
  change (leftTranslation c.val).hom.left (evaluateSection y) ∈ Y
  rw [translation_apply_evaluate_comm J]
  exact hi c.property

omit [IsAlgClosed k] in
private theorem isClosed_singleton_evaluateSection (s : Jpt) :
    IsClosed ({evaluateSection s} : Set J.toScheme) := by
  have hOne : Subsingleton (𝟙_ (Over B)).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hNonempty : Nonempty (𝟙_ (Over B)).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hs : IsClosedImmersion s.left :=
    isClosedImmersion_of_comp_eq_id _ _ (s.w.trans Over.tensorUnit_hom)
  have hr : Set.range s.left = {evaluateSection s} := by
    rw [Set.range_eq_singleton_iff]
    intro x
    exact congrArg s.left (Subsingleton.elim _ _)
  rw [← hr]
  exact s.left.isClosedEmbedding.isClosed_range

private theorem subsingleton_of_finite_irreducible_closed
    (C : Set J.toScheme) (hC : IsClosed C) (hIrr : IsIrreducible C) (hFin : C.Finite) :
    C.Subsingleton := by
  let R := C ∩ rationalPointSet G
  have hRFin : R.Finite := hFin.subset inter_subset_left
  have hR : IsClosed R := by
    have he : R = ⋃ x ∈ R, ({x} : Set J.toScheme) := by ext x; simp
    rw [he]
    refine hRFin.isClosed_biUnion fun x hx => ?_
    obtain ⟨s, rfl⟩ := hx.2
    exact isClosed_singleton_evaluateSection J s
  have hEq : R = C := hR.closure_eq.symm.trans
    (closure_inter_rationalPointSet_eq_of_isAlgClosed J C hC)
  have hf : Finite C := hFin.to_subtype
  have hCover : C ⊆ ⋃ x : C, ({x.val} : Set J.toScheme) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨x, hx⟩ := hIrr.exists_subset_of_subset_iUnion (fun x : C => by
    have hr' : x.val ∈ R := by rw [hEq]; exact x.property
    have hr : x.val ∈ rationalPointSet G := hr'.2
    obtain ⟨s, hs⟩ := hr
    exact (congrArg (fun z => ({z} : Set J.toScheme)) hs) ▸
      isClosed_singleton_evaluateSection J s) hCover
  exact subsingleton_singleton.anti hx

omit [IsAlgClosed k] in
private theorem finite_of_topologicalKrullDim_le_zero_of_isClosed
    (C : Set J.toScheme) (hC : IsClosed C) (hDim : topologicalKrullDim C ≤ 0) : C.Finite := by
  have : IsNoetherian J.toScheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace C := hC.isClosedEmbedding_subtypeVal.noetherianSpace
  have hD (D : irreducibleComponents C) : (D.val : Set C).Finite := by
    have hDs : IrreducibleSpace D.val := Subtype.irreducibleSpace D.property.1
    have hNonempty : Nonempty (IrreducibleCloseds D.val) :=
      ⟨⟨univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    have hd : topologicalKrullDim D.val = 0 := le_antisymm
      ((topologicalKrullDim_subspace_le C D.val).trans hDim) Order.krullDim_nonneg
    have : Subsingleton D.val := topologicalKrullDim_eq_zero_iff_subsingleton.mp hd
    exact Set.toFinite _
  have hFin : Finite (irreducibleComponents C) := (NoetherianSpace.finite_irreducibleComponents
    (α := C)).to_subtype
  have hUnion : (Set.univ : Set C) = ⋃ D : irreducibleComponents C, D.val := by
    ext x
    exact ⟨fun _ => mem_iUnion.mpr ⟨⟨irreducibleComponent x,
      irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩,
      fun _ => mem_univ _⟩
  have hTop := Set.finite_iUnion hD
  rw [← hUnion] at hTop
  have : Finite C := Finite.of_finite_univ hTop
  exact Set.toFinite _

/-- One general translate cuts the dimension by one down to the bound.
Zero-dimensional components can remain. -/
theorem exists_translate_intersection_krullDim_le
    (Y C : Set J.toScheme) (hY : IsClosed Y) (hIrr : IsIrreducible Y)
    (hStab : (translationStabilizerLocus J Y).Finite) (hC : IsClosed C) (n : ℕ)
    (hDim : topologicalKrullDim C ≤ (n : WithBot ℕ∞) + 1) :
    ∃ y : Jpt, evaluateSection y ∈ Y ∧
      topologicalKrullDim (C ∩ (leftTranslation y).hom.left ⁻¹' Y : Set J.toScheme) ≤ n := by
  have : IsNoetherian J.toScheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace C := hC.isClosedEmbedding_subtypeVal.noetherianSpace
  let I := irreducibleComponents C
  have hIFin : Finite I := (NoetherianSpace.finite_irreducibleComponents (α := C)).to_subtype
  let D (i : I) : Set J.toScheme := Subtype.val '' i.val
  have hD (i : I) : IsClosed (D i) :=
    hC.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ i.property)
  have hDC (i : I) : D i ⊆ C := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  have hIrrD (i : I) : IsIrreducible (D i) := i.property.1.image _ continuous_subtypeVal.continuousOn
  obtain ⟨y, hy, hAvoid⟩ := exists_point_avoiding_translate_containment J Y hY hIrr hStab
    (κ := {i : I // (D i).Infinite}) (fun i => D i.val) (fun i => hD i.val) Subtype.property
  let V := (leftTranslation y).hom.left ⁻¹' Y
  let S := C ∩ V
  have hV : IsClosed V := hY.preimage (leftTranslation y).hom.left.continuous
  refine ⟨y, hy, ?_⟩
  change topologicalKrullDim S ≤ n
  have hCover (x : S) : ∃ i : I, x ∈ (Subtype.val : S → J.toScheme) ⁻¹' D i := by
    let z : C := ⟨x.val, x.property.1⟩
    exact ⟨⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩,
      ⟨z, mem_irreducibleComponent, rfl⟩⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed
    (fun i : I => (Subtype.val : S → J.toScheme) ⁻¹' D i)
    (fun i => (hD i).preimage continuous_subtypeVal) hCover]
  apply iSup_le
  intro i
  have hSub : D i ∩ S = D i ∩ V := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hDC i hx.1, hx.2⟩⟩
  rw [IsEmbedding.subtypeVal.topologicalKrullDim_preimage, Subtype.range_val, hSub]
  by_cases hi : (D i).Finite
  · have hsi : Subsingleton (D i) :=
      (subsingleton_of_finite_irreducible_closed J _ (hD i) (hIrrD i) hi).coe_sort
    exact ((IsEmbedding.inclusion inter_subset_left).isInducing.topologicalKrullDim_le.trans
      (topologicalKrullDim_zero_of_discreteTopology (D i))).trans (by positivity)
  · have hProp : D i ∩ V ⊂ D i := ssubset_iff_subset_not_subset.mpr
      ⟨inter_subset_left, fun h => hAvoid ⟨i, hi⟩ fun _ hx => (h hx).2⟩
    have hDdim : topologicalKrullDim (D i) ≤ (n : WithBot ℕ∞) + 1 :=
      (IsEmbedding.inclusion (hDC i)).isInducing.topologicalKrullDim_le.trans hDim
    have hnTop : (n : WithBot ℕ∞) + 1 ≠ ⊤ := by
      rw [← Nat.cast_succ]
      change (↑((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≠ ↑(⊤ : ℕ∞)
      exact fun h => ENat.natCast_ne_top _ (WithBot.coe_injective h)
    have hFinite : topologicalKrullDim (D i ∩ V : Set J.toScheme) ≠ ⊤ :=
      ne_top_of_le_ne_top hnTop
        ((IsEmbedding.inclusion inter_subset_left).isInducing.topologicalKrullDim_le.trans hDdim)
    exact ENat.WithBot.lt_add_one_iff.mp
      (((hIrrD i).topologicalKrullDim_lt ((hD i).inter hV) hProp hFinite).trans_le hDdim)

/-- Successive general translates from different closed subvarieties
of finite stabilizer cut an initial dimension at most n down to a finite set. -/
theorem exists_finite_intersection_of_varied_translates (n : ℕ)
    (C : Set J.toScheme) (hC : IsClosed C) (hDim : topologicalKrullDim C ≤ (n : WithBot ℕ∞))
    (Y : Fin n → Set J.toScheme) (hY : ∀ i, IsClosed (Y i))
    (hIrr : ∀ i, IsIrreducible (Y i))
    (hStab : ∀ i, (translationStabilizerLocus J (Y i)).Finite) :
    ∃ y : Fin n → Jpt, (∀ i, evaluateSection (y i) ∈ Y i) ∧
      (C ∩ ⋂ i, (leftTranslation (y i)).hom.left ⁻¹' Y i).Finite := by
  induction n generalizing C with
  | zero =>
    let y : Fin 0 → Jpt := Fin.elim0
    refine ⟨y, (fun i => Fin.elim0 i), ?_⟩
    simpa only [iInter_of_empty, inter_univ] using
      finite_of_topologicalKrullDim_le_zero_of_isClosed J C hC (by simpa using hDim)
  | succ n ih =>
    obtain ⟨a, ha, hCut⟩ :=
      exists_translate_intersection_krullDim_le J (Y 0) C (hY 0) (hIrr 0) (hStab 0) hC n
        (by simpa only [Nat.cast_succ] using hDim)
    let C' := C ∩ (leftTranslation a).hom.left ⁻¹' Y 0
    have hC' : IsClosed C' := hC.inter ((hY 0).preimage (leftTranslation a).hom.left.continuous)
    obtain ⟨y, hy, hFinite⟩ := ih C' hC' hCut (fun i => Y i.succ) (fun i => hY i.succ)
      (fun i => hIrr i.succ) (fun i => hStab i.succ)
    let z : Fin (n + 1) → Jpt := Fin.cons a y
    have hz (i) : evaluateSection (z i) ∈ Y i :=
      Fin.cases (by simpa only [z, Fin.cons_zero] using ha)
        (fun j => by simpa only [z, Fin.cons_succ] using hy j) i
    refine ⟨z, hz, ?_⟩
    have hEq : C ∩ ⋂ i, (leftTranslation (z i)).hom.left ⁻¹' Y i =
        C' ∩ ⋂ i, (leftTranslation (y i)).hom.left ⁻¹' Y i.succ := by
      ext x
      simp only [C', mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨⟨hx, by simpa only [z, Fin.cons_zero] using h 0⟩,
          fun i => by simpa only [z, Fin.cons_succ] using h i.succ⟩
      · rintro ⟨⟨hx, ha⟩, h⟩
        exact ⟨hx, fun i => Fin.cases
          (by simpa only [z, Fin.cons_zero] using ha)
          (fun j => by simpa only [z, Fin.cons_succ] using h j) i⟩
    rwa [hEq]

end
end GonalityDensity

#print axioms GonalityDensity.exists_point_avoiding_translate_containment
#print axioms GonalityDensity.exists_translate_intersection_krullDim_le
#print axioms GonalityDensity.exists_finite_intersection_of_varied_translates
