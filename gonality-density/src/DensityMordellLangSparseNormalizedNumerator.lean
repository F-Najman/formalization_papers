import DensityMordellLangOriginalChartNumerator

open Finset MvPolynomial Height

namespace GonalityDensity

/-- Injectively selected monomial coefficients keep their common normalization
when written as the joint supported coefficient tuple of the polynomial family. -/
theorem sparse_normalized_numerator_coefficients
    {k J I σ : Type*} [Field k] [NumberField k] [Fintype J] [Finite I] [DecidableEq I]
    (b : J ↪ I × (σ →₀ ℕ)) (z : J → k) (hz : ∃ j, z j = 1) :
    let Q (i : I) := ∑ j : J, if (b j).1 = i then monomial (b j).2 (z j) else 0
    (∃ q : Σ i : I, (Q i).support, (Q q.1).coeff q.2 = 1) ∧
    logHeight (fun q : Σ i : I, (Q i).support => (Q q.1).coeff q.2) ≤ logHeightAff z := by
  classical
  intro Q
  have hc (j : J) : (Q (b j).1).coeff (b j).2 = z j := by
    dsimp only [Q]
    rw [coeff_sum,Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      by_cases h : (b l).1 = (b j).1
      · have h' : (b l).2 ≠ (b j).2 := fun hs => hl (b.injective (Prod.ext h hs))
        simp [h, coeff_monomial, h']
      · simp [h]
    · simp
  have hcov (q : Σ i : I, (Q i).support) : ∃ j, (Q q.1).coeff q.2 = z j := by
    by_contra! h
    have hne := (mem_support_iff.mp q.2.property)
    apply hne
    dsimp only [Q]
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h₁ : (b j).1 = q.1
    · by_cases h₂ : (b j).2 = q.2.val
      · have hu := hc j
        rw [h₁,h₂] at hu
        exact (h j hu).elim
      · simp [h₁,coeff_monomial,h₂]
    · simp [h₁]
  obtain ⟨j,hj⟩ := hz
  have hm : (b j).2 ∈ (Q (b j).1).support := mem_support_iff.mpr (by rw [hc,hj]; exact one_ne_zero)
  refine ⟨⟨⟨(b j).1,⟨(b j).2,hm⟩⟩,(hc j).trans hj⟩,?_⟩
  let f (q : Σ i : I, (Q i).support) := Classical.choose (hcov q)
  have he : (fun q : Σ i : I, (Q i).support => (Q q.1).coeff q.2) = z ∘ f := by
    funext q
    exact Classical.choose_spec (hcov q)
  rw [he]
  exact (logHeight_comp_le _ _).trans (logHeight_le_logHeightAff _)

/-- The selected original homogeneous monomials set the block degrees
of the full sparse numerator tuple. -/
theorem sparse_numerator_monomialBlockDegree {k J I σ ι : Type*}
    [Field k] [Fintype J] [DecidableEq I] [DecidableEq ι]
    (b : J → I × (σ →₀ ℕ)) (z : J → k) (p : σ → ι) (D : ι → ℕ)
    (hD : ∀ j i, monomialBlockDegree p (b j).2 i ≤ D i) :
    let Q (i : I) := ∑ j : J, if (b j).1 = i then monomial (b j).2 (z j) else 0
    ∀ j e, e ∈ (Q j).support → ∀ i, monomialBlockDegree p e i ≤ D i := by
  classical
  intro Q j e he i
  have hm : ∃ t, (b t).2 = e := by
    by_contra! h
    apply mem_support_iff.mp he
    dsimp only [Q]
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h' : (b t).1 = j <;> simp [h',coeff_monomial,h t]
  obtain ⟨t,rfl⟩ := hm
  exact hD t i

#print axioms sparse_normalized_numerator_coefficients
#print axioms sparse_numerator_monomialBlockDegree

end GonalityDensity
