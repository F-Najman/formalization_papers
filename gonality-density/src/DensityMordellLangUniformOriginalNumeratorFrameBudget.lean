import DensityMordellLangOriginalChartAffineCoordinates

/-! # Uniform coefficients for growing original-chart numerators -/

open Finset MvPolynomial Height AdmissibleAbsValues

namespace GonalityDensity

universe u

/-- All block coefficients in the growing numerator height estimate have a
common bound depending only on the allowed integer coordinate frames. -/
theorem exists_uniform_originalNumeratorFrameBudget
    {k : Type u} {κ : Type*} [Field k] [NumberField k] [Fintype κ]
    {α σ : κ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {n : κ → ℕ} (L : κ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ∀ i, Module.Basis (Option (σ i ⊕ Fin (n i))) k (α i → k)),
        (∀ i a j, ∃ t : ℕ, t ≤ L i ∧ b i a j = (t : k)) →
        ∀ i, logHeightAff (fun a : α i × Option (σ i ⊕ Fin (n i)) =>
            projectionFrameInverse (b i) a.1 a.2) +
          totalWeight k * (Fintype.card (Σ i, α i) +
            Fintype.card (Σ i, σ i ⊕ Fin (n i)) + 1) * Real.log 2 ≤ C := by
  classical
  choose B hB h using fun i : κ =>
    exists_uniform_projectionFrameInverse_affine_height
      (k := k) (α := α i) (σ := σ i) (n := n i) (L i)
  let U : ℝ := totalWeight k * (Fintype.card (Σ i, α i) +
            Fintype.card (Σ i, σ i ⊕ Fin (n i)) + 1) * Real.log 2
  refine ⟨(∑ i, B i) + U, add_nonneg (Finset.sum_nonneg fun i _ => hB i) (by dsimp [U]; positivity),?_⟩
  intro b hb i
  exact add_le_add_left ((h i (b i) (hb i)).trans
    (Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i))) U

#print axioms exists_uniform_originalNumeratorFrameBudget

end GonalityDensity
