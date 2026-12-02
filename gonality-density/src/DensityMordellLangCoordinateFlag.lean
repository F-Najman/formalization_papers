import Mathlib.Combinatorics.Matroid.Map
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Transcendence coordinates compatible with a flag of coordinate blocks -/

open Set

namespace GonalityDensity

/-- One matroid basis can be chosen compatibly with every member of a finite
increasing flag. Its restriction to each member of the flag is a basis there. -/
theorem exists_matroidBasis_inter_of_flag {α : Type*} (M : Matroid α)
    (S : ℕ → Set α) (hS : Monotone S) (hG : ∀ n, S n ⊆ M.E) (N : ℕ) :
    ∃ B, M.IsBasis B (S N) ∧ ∀ n ≤ N, M.IsBasis (B ∩ S n) (S n) := by
  induction N with
  | zero =>
    obtain ⟨B, hB⟩ := M.exists_isBasis (S 0) (hG 0)
    refine ⟨B, hB, fun n hn ↦ ?_⟩
    have he : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    simpa only [inter_eq_left.mpr hB.subset] using hB
  | succ N ih =>
    obtain ⟨B, hB, hflag⟩ := ih
    obtain ⟨C, hC, hCB⟩ := hB.exists_isBasis_inter_eq_of_superset (hS (Nat.le_succ N)) (hG (N + 1))
    refine ⟨C, hC, fun n hn ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hn
    · simpa only [inter_eq_left.mpr hC.subset] using hC
    · have hle : n ≤ N := Nat.le_of_lt_succ hn
      have heq : C ∩ S n = B ∩ S n := by
        rw [← hCB, inter_assoc, inter_eq_right.mpr (hS hle)]
      rw [heq]
      exact hflag n hle

/-- For a coordinate family in an extension field, one can select independent
coordinates that span every stage of a finite increasing flag algebraically.
The remaining coordinates give the variables on a transverse slice. -/
theorem exists_residueCoordinateBasis_inter_of_flag
    {k F α : Type*} [Field k] [Field F] [Algebra k F]
    (a : α → F) (S : ℕ → Set α) (hS : Monotone S) (N : ℕ) :
    ∃ B ⊆ S N, AlgebraicIndepOn k a B ∧
      ∀ n ≤ N, ∀ j ∈ S n, IsAlgebraic (Algebra.adjoin k (a '' (B ∩ S n))) (a j) := by
  let M := (AlgebraicIndependent.matroid k F).comap a
  have hG (n : ℕ) : S n ⊆ M.E := by simp [M]
  obtain ⟨B, hB, hFlag⟩ := exists_matroidBasis_inter_of_flag M S hS hG N
  have hData := Matroid.comap_isBasis_iff.mp hB
  rcases hData with ⟨hImage, hInj, hSub⟩
  have hAI : AlgebraicIndepOn k id (a '' B) :=
    (AlgebraicIndependent.matroid_isBasis_iff.mp hImage).1
  refine ⟨B, hSub, ?_, ?_⟩
  · let f : B → (a '' B) := fun b ↦ ⟨a b, mem_image_of_mem a b.property⟩
    have hf : Function.Injective f := fun x y h ↦ Subtype.ext
      (hInj x.property y.property (congrArg Subtype.val h))
    exact hAI.comp f hf
  · intro n hn j hj
    have h := (Matroid.comap_isBasis_iff.mp (hFlag n hn)).1
    exact (AlgebraicIndependent.matroid_isBasis_iff.mp h).2.2 _ (mem_image_of_mem a hj)

end GonalityDensity

#print axioms GonalityDensity.exists_residueCoordinateBasis_inter_of_flag
