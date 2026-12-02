import Mathlib.Topology.KrullDimension

/-! # A common irreducible component in a nested family of closed loci -/

open Set TopologicalSpace Order

namespace GonalityDensity

variable {X : Type*} [TopologicalSpace X]

/-- Component of a closed locus, regarded as an irreducible closed subset
of the ambient space. -/
def IsComponentOf (C : IrreducibleCloseds X) (Z : Set X) : Prop :=
  Maximal (fun D : IrreducibleCloseds X ↦ (D : Set X) ⊆ Z) C

private theorem isIrreducible_preimage_subtype_of_subset {W Z : Set X}
    (hW : IsIrreducible W) (h : W ⊆ Z) :
    IsIrreducible ((Subtype.val : Z → X) ⁻¹' W) := by
  let f : W → Z := fun w ↦ ⟨w, h w.property⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  let : IrreducibleSpace W := isIrreducible_iff_irreducibleSpace.mp hW
  have himage : f '' (univ : Set W) = (Subtype.val : Z → X) ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨w, _, rfl⟩
      exact w.property
    · intro hz
      exact ⟨⟨z, hz⟩, mem_univ _, Subtype.ext rfl⟩
  rw [← himage]
  exact (IrreducibleSpace.isIrreducible_univ (X := W)).image f hf.continuousOn

private theorem exists_componentOf_containing {Z : Set X} (hZ : IsClosed Z)
    (W : IrreducibleCloseds X) (hW : (W : Set X) ⊆ Z) :
    ∃ C : IrreducibleCloseds X, W ≤ C ∧ IsComponentOf C Z := by
  let i : Z → X := Subtype.val
  have hi : Topology.IsClosedEmbedding i := hZ.isClosedEmbedding_subtypeVal
  obtain ⟨U, hU, hWU⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (i ⁻¹' (W : Set X)) (isIrreducible_preimage_subtype_of_subset W.isIrreducible hW)
  let C : IrreducibleCloseds X :=
    ⟨i '' U, hU.1.image i hi.continuous.continuousOn,
      hi.isClosedMap U (isClosed_of_mem_irreducibleComponents _ hU)⟩
  have hWC : W ≤ C := by
    intro w hw
    exact ⟨⟨w, hW hw⟩, hWU hw, rfl⟩
  refine ⟨C, hWC, ⟨?_, ?_⟩⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · intro D hD hCD
    have hirr := isIrreducible_preimage_subtype_of_subset D.isIrreducible hD
    have hUD : U ⊆ i ⁻¹' (D : Set X) := fun z hz ↦ hCD ⟨z, hz, rfl⟩
    have hDU := hU.2 hirr hUD
    intro d hd
    exact ⟨⟨d, hD hd⟩, hDU hd, rfl⟩

/-- In dimension at most D, expanding through D+2 closed loci produces a
component common to two successive loci and containing the original irreducible set. -/
theorem exists_componentOf_successive_of_dimension
    (D : ℕ) (hD : topologicalKrullDim X ≤ D)
    (Z : ℕ → Set X) (hmono : Monotone Z) (hclosed : ∀ n, IsClosed (Z n))
    (W : IrreducibleCloseds X) (hW : (W : Set X) ⊆ Z 0) :
    ∃ n ≤ D, ∃ C : IrreducibleCloseds X, W ≤ C ∧
      IsComponentOf C (Z n) ∧ IsComponentOf C (Z (n + 1)) := by
  classical
  let choose (n : ℕ) (C : IrreducibleCloseds X) (hC : (C : Set X) ⊆ Z n) :=
    exists_componentOf_containing (hclosed n) C hC
  let s : (n : ℕ) → {C : IrreducibleCloseds X // IsComponentOf C (Z n)} :=
    Nat.rec ⟨(choose 0 W hW).choose, (choose 0 W hW).choose_spec.2⟩ fun n C ↦
      let e := choose (n + 1) C (C.2.1.trans (hmono (Nat.le_succ n)))
      ⟨e.choose, e.choose_spec.2⟩
  have hstep (n : ℕ) : (s n).1 ≤ (s (n + 1)).1 := by
    let e := choose (n + 1) (s n).1 ((s n).2.1.trans (hmono (Nat.le_succ n)))
    change (s n).1 ≤ e.choose
    exact e.choose_spec.1
  have hWs (n : ℕ) : W ≤ (s n).1 :=
    ((choose 0 W hW).choose_spec.1).trans
      (monotone_nat_of_le_succ hstep (Nat.zero_le n))
  by_contra! h
  have hl (n : ℕ) (hn : n ≤ D) : (s n).1 < (s (n + 1)).1 := by
    refine lt_of_le_of_ne (hstep n) fun he ↦ ?_
    exact h n hn (s n).1 (hWs n) (s n).2 (he ▸ (s (n + 1)).2)
  let t : LTSeries (IrreducibleCloseds X) :=
    LTSeries.mk (D + 1) (fun n ↦ (s n).1)
      (Fin.strictMono_iff_lt_succ.mpr fun n ↦ hl n (by omega))
  have hle := (LTSeries.length_le_krullDim t).trans hD
  exact (show ¬ (((D + 1 : ℕ) : WithBot ℕ∞) ≤ D) by exact_mod_cast Nat.not_succ_le_self D) hle

end GonalityDensity

#print axioms GonalityDensity.exists_componentOf_successive_of_dimension
