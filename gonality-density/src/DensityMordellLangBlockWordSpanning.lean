import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GonalityDensity

open Finset

/-- Stable low spanning families on the factors generate the whole product
function field when the coordinates generate it as an algebra. -/
theorem span_prod_eq_top_of_scaled_block_multiplication
    {K L κ : Type*} [Field K] [Field L] [Algebra K L] [Fintype κ] [DecidableEq κ]
    {σ I : κ → Type*} [∀ i, Fintype (I i)]
    (x : ∀ i, σ i → L) (u : ∀ i, I i → L) (j₀ : ∀ i, I i)
    (hu : ∀ i, u i (j₀ i) = 1)
    (hgen : Algebra.adjoin K (Set.range (fun j : Σ i, σ i ↦ x j.1 j.2)) = ⊤)
    (δ : κ → K) (hδ : ∀ i, δ i ≠ 0)
    (M : ∀ i, σ i → I i → I i → K)
    (hM : ∀ i l j, δ i • (x i l * u i j) = ∑ a, M i l a j • u i a) :
    Submodule.span K (Set.range (fun j : ∀ i, I i ↦ ∏ i, u i (j i))) = ⊤ := by
  classical
  let f (z : ∀ i, I i) := ∏ i, u i (z i)
  let V := Submodule.span K (Set.range f)
  let W : Subalgebra K L := {
    carrier := {a | ∀ v ∈ V, a * v ∈ V}
    mul_mem' {a b} ha hb v hv := by rw [mul_assoc]; exact ha _ (hb _ hv)
    add_mem' {a b} ha hb v hv := by rw [add_mul]; exact V.add_mem (ha _ hv) (hb _ hv)
    zero_mem' v _ := by simp
    one_mem' v hv := by simpa using hv
    algebraMap_mem' c v hv := by rw [← Algebra.smul_def]; exact V.smul_mem _ hv }
  have hx (i : κ) (l : σ i) : x i l ∈ W := by
    intro v hv
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact V.add_mem ha hb)
      (fun c z _ hz ↦ by rw [Algebra.mul_smul_comm]; exact V.smul_mem _ hz) hv
    obtain ⟨j,rfl⟩ := hz
    have hsplit : f j = u i (j i) * ∏ t ∈ univ.erase i, u t (j t) :=
      (Finset.mul_prod_erase _ _ (mem_univ i)).symm
    rw [hsplit,← mul_assoc]
    have hScaled :
        δ i • ((x i l * u i (j i)) * ∏ t ∈ univ.erase i, u t (j t)) =
        ∑ a, M i l a (j i) • f (Function.update j i a) := by
      rw [← Algebra.smul_mul_assoc,hM,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Algebra.smul_mul_assoc]
      congr 1
      rw [show f (Function.update j i a) =
        u i ((Function.update j i a) i) * ∏ t ∈ univ.erase i, u t ((Function.update j i a) t)
        from (Finset.mul_prod_erase _ _ (mem_univ i)).symm,Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro t ht
      rw [Function.update_of_ne (mem_erase.mp ht).1]
    have hmem := V.sum_mem (fun a (_ : a ∈ (univ : Finset (I i))) ↦
      V.smul_mem (M i l a (j i)) (Submodule.subset_span (Set.mem_range_self (Function.update j i a))))
    rw [← hScaled] at hmem
    have hh := V.smul_mem (δ i)⁻¹ hmem
    rwa [smul_smul,inv_mul_cancel₀ (hδ i),one_smul] at hh
  have hW : W = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact hx j.1 j.2
  have h1 : (1 : L) ∈ V := by
    have h := Submodule.subset_span (R := K) (Set.mem_range_self (f := f) j₀)
    simpa [f,hu] using h
  apply top_unique
  intro z _
  have hz : z ∈ W := by rw [hW]; simp
  simpa only [mul_one] using hz 1 h1

end GonalityDensity

#print axioms GonalityDensity.span_prod_eq_top_of_scaled_block_multiplication
