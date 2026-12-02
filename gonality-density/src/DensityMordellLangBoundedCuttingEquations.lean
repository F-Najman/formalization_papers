import DensityMordellLangBoundedAffineAvoidance

/-! # Bounded coefficients for cutting equations avoiding finitely many ideals -/

namespace GonalityDensity

open Finset

/-- If each forbidden subspace misses some point in an affine family, one
combination avoids them all with nonnegative integer coefficients whose
sum is at most the number of forbidden subspaces. -/
theorem exists_small_affine_combination_avoiding_submodules {k M σ ι : Type*}
    [Field k] [CharZero k] [AddCommGroup M] [Module k M]
    [Fintype σ] [Fintype ι] (offset : M) (f : σ → M)
    (V : ι → Submodule k M)
    (hV : ∀ i, ∃ x : σ → k, offset + ∑ j, x j • f j ∉ V i) :
    ∃ c : σ → ℕ, (∑ j, c j) ≤ Fintype.card ι ∧
      ∀ i, offset + ∑ j, (c j : k) • f j ∉ V i := by
  let L : (σ → k) →ₗ[k] M :=
    { toFun := fun x ↦ ∑ j, x j • f j
      map_add' := fun x y ↦ by simp [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun a x ↦ by simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }
  let A : (σ → k) →ᵃ[k] M := AffineMap.const k (σ → k) offset + L.toAffineMap
  let U (i : ι) := (V i).toAffineSubspace.comap A
  have hU (i : ι) : U i ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hV i
    intro h
    have hx' : x ∈ U i := h.symm ▸ AffineSubspace.mem_top _ _ _
    exact hx (AffineSubspace.mem_comap.mp hx')
  obtain ⟨c, hc, hAvoid⟩ := exists_nat_point_avoiding_affineSubspaces U hU
  refine ⟨c, hc, fun i hi ↦ hAvoid i ?_⟩
  exact AffineSubspace.mem_comap.mpr hi

/-- A family of prospective cutting equations can be combined with bounded
natural coefficients to avoid finitely many ideals as soon as each ideal
misses at least one equation. The combination lies in the ideal containing
the original family. -/
theorem exists_small_cutting_equation_avoiding_ideals {k R σ ι : Type*}
    [Field k] [CharZero k] [CommRing R] [Algebra k R] [Fintype σ] [Fintype ι]
    (I : Ideal R) (f : σ → R) (hf : ∀ j, f j ∈ I) (J : ι → Ideal R)
    (hJ : ∀ i, ∃ j, f j ∉ J i) :
    ∃ c : σ → ℕ, (∑ j, c j) ≤ Fintype.card ι ∧
      (∑ j, (c j : k) • f j) ∈ I ∧ ∀ i, (∑ j, (c j : k) • f j) ∉ J i := by
  classical
  let V (i : ι) : Submodule k R := (J i).restrictScalars k
  have hV (i : ι) : ∃ x : σ → k, (0 : R) + ∑ j, x j • f j ∉ V i := by
    obtain ⟨j, hj⟩ := hJ i
    let x : σ → k := Pi.single j 1
    refine ⟨x, ?_⟩
    have heq : (∑ i, x i • f i) = f j := by simp [x, Pi.single_apply]
    rw [zero_add, heq]
    exact hj
  obtain ⟨c, hc, hAvoid⟩ := exists_small_affine_combination_avoiding_submodules 0 f V hV
  refine ⟨c, hc, I.sum_mem (fun i _ ↦ ?_), fun i ↦ ?_⟩
  · rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hf i)
  · have hi := hAvoid i
    rw [zero_add] at hi
    exact hi

end GonalityDensity

#print axioms GonalityDensity.exists_small_affine_combination_avoiding_submodules
#print axioms GonalityDensity.exists_small_cutting_equation_avoiding_ideals
