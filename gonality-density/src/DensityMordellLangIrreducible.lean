import DensityMordellLangSubgroup
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The irreducible arithmetic Mordell–Lang criterion

The finite arithmetic coset cover is equivalent to the assertion that a closed
irreducible subset with dense rational points is a rational abelian coset.
-/

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open TopologicalSpace

/-- Decompose the closure into finitely many irreducible closed components, each
of which meets the original set densely. -/
theorem exists_finite_irreducible_dense_decomposition
    {T : Type*} [TopologicalSpace T] [NoetherianSpace T] (S : Set T) :
    ∃ (n : ℕ) (C : Fin n → Set T), closure S = ⋃ i, C i ∧
      (∀ i, IsClosed (C i)) ∧ (∀ i, IsIrreducible (C i)) ∧
      ∀ i, closure (S ∩ C i) = C i := by
  classical
  obtain ⟨D, hDfin, hDclosed, hDirr, hD⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := S))
  let M := {U : Set T | Maximal (· ∈ D) U}
  have hMfin : M.Finite := hDfin.subset fun _ hu ↦ hu.1
  have := hMfin.fintype
  let e := Fintype.equivFin M
  let C (i : Fin (Fintype.card M)) : Set T := (e.symm i).val
  have hclosure : closure S = ⋃ i, C i := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hD ▸ hx)
      obtain ⟨V, hUV, hV⟩ := hDfin.exists_le_maximal hU
      let v : M := ⟨V, hV⟩
      exact Set.mem_iUnion.mpr ⟨e v, by simpa [C, v] using hUV hxU⟩
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [hD]
      exact Set.mem_sUnion.mpr ⟨C i, (e.symm i).property.1, hi⟩
  have hclosed (i : Fin (Fintype.card M)) : IsClosed (C i) :=
    hDclosed _ (e.symm i).property.1
  have hirr (i : Fin (Fintype.card M)) : IsIrreducible (C i) :=
    hDirr _ (e.symm i).property.1
  refine ⟨_, C, hclosure, hclosed, hirr, ?_⟩
  exact closure_inter_eq_of_irreducible_decomposition hclosure hclosed hirr
    (fun i j hij ↦ ((e.symm i).property.2 (e.symm j).property.1 hij).antisymm hij)

variable {k : Type u} [Field k]

/-- The arithmetic assertion for a single rationally dense irreducible closed set. -/
def MordellLangIrreducibleCriterion (J : AbelianVariety k) : Prop :=
  ∀ Z : Set J.toScheme, IsClosed Z → IsIrreducible Z →
    closure (Z ∩ rationalPointSet J.toOver) = Z →
    ∃ c : RationalAbelianCoset J, Set.range c.embedding.left = Z

/-- The uniform arithmetic input is equivalent to the irreducible criterion. -/
theorem mordellLangRationalCosetCover_iff_irreducibleCriterion (J : AbelianVariety k) :
    MordellLangRationalCosetCover J ↔ MordellLangIrreducibleCriterion J := by
  constructor
  · intro hCover Z hZ hIrr hDense
    obtain ⟨n, c, hc, hsubset⟩ := hCover Z hZ
    have hclosed (i : Fin n) : IsClosed (Set.range (c i).embedding.left) :=
      (c i).embedding.left.isClosedEmbedding.isClosed_range
    have hUnion : Z ⊆ ⋃ i, Set.range (c i).embedding.left := by
      rw [← hDense]
      exact closure_minimal hsubset (isClosed_iUnion_of_finite hclosed)
    obtain ⟨i, hi⟩ := hIrr.exists_subset_of_subset_iUnion hclosed hUnion
    exact ⟨c i, (hc i).antisymm hi⟩
  · intro hCrit Z hZ
    have : IsLocallyNoetherian J.toScheme :=
      LocallyOfFiniteType.isLocallyNoetherian J.toOver.hom
    have : CompactSpace J.toScheme := QuasiCompact.compactSpace_of_compactSpace J.toOver.hom
    have : IsNoetherian J.toScheme := ⟨⟩
    let S := Z ∩ rationalPointSet J.toOver
    obtain ⟨n, C, hC, hClosed, hIrr, hDense⟩ := exists_finite_irreducible_dense_decomposition S
    have hCZ (i : Fin n) : C i ⊆ Z := by
      calc
        C i ⊆ ⋃ j, C j := Set.subset_iUnion C i
        _ = closure S := hC.symm
        _ ⊆ Z := closure_minimal Set.inter_subset_left hZ
    have h (i : Fin n) : closure (C i ∩ rationalPointSet J.toOver) = C i := by
      have hEq : S ∩ C i = C i ∩ rationalPointSet J.toOver := by
        ext x
        exact ⟨fun hx ↦ ⟨hx.2, hx.1.2⟩, fun hx ↦ ⟨⟨hCZ i hx.1, hx.2⟩, hx.1⟩⟩
      rw [← hEq]
      exact hDense i
    choose c hc using fun i : Fin n ↦ hCrit (C i) (hClosed i) (hIrr i) (h i)
    refine ⟨n, c, fun i ↦ hc i ▸ hCZ i, ?_⟩
    simp only [hc, ← hC]
    exact subset_closure

end

end GonalityDensity

#print axioms GonalityDensity.exists_finite_irreducible_dense_decomposition
#print axioms GonalityDensity.mordellLangRationalCosetCover_iff_irreducibleCriterion
