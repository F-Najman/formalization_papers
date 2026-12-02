import DensityMordellLangSparseNormalizedNumerator
import Mathlib.Data.Finsupp.Multiset

open Finset MvPolynomial

namespace GonalityDensity

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, DecidableEq (α i)] {d : ι → ℕ}

/-- A tuple of symmetric basis monomials as the single exponent vector on
the disjoint union of the original projective coordinates. -/
noncomputable def nativeSymmetricMonomialExponent (m : ∀ i, Sym (α i) (d i)) :
    (Σ i, α i) →₀ ℕ :=
  Finsupp.sigmaFinsuppEquivPiFinsupp.symm (fun i => (m i : Multiset (α i)).toFinsupp)

theorem nativeSymmetricMonomialExponent_injective :
    Function.Injective (nativeSymmetricMonomialExponent :
      (∀ i, Sym (α i) (d i)) → (Σ i, α i) →₀ ℕ) := by
  intro m n h
  have hh := Finsupp.sigmaFinsuppEquivPiFinsupp.symm.injective h
  funext i
  exact Subtype.ext (Multiset.toFinsupp.injective (congrFun hh i))

@[simp] theorem nativeSymmetricMonomialExponent_apply
    (m : ∀ i, Sym (α i) (d i)) (i : ι) (j : α i) :
    nativeSymmetricMonomialExponent m ⟨i,j⟩ = (m i : Multiset (α i)).count j := by
  rw [← Finsupp.sigmaFinsuppEquivPiFinsupp_apply]
  exact congrArg (fun z : ∀ i, α i →₀ ℕ => z i j) (Equiv.apply_symm_apply _ _)

private theorem nativeSymmetricMonomialExponent_support (m : ∀ i, Sym (α i) (d i)) :
    (nativeSymmetricMonomialExponent m).support =
      univ.sigma fun i => (m i : Multiset (α i)).toFinsupp.support := by
  classical
  ext x
  rcases x with ⟨i,j⟩
  simp [Finsupp.mem_support_iff,Multiset.toFinsupp_apply]

/-- Every block has exactly the degree prescribed by its symmetric index. -/
theorem nativeSymmetricMonomialExponent_blockDegree
    (m : ∀ i, Sym (α i) (d i)) (i : ι) :
    monomialBlockDegree Sigma.fst (nativeSymmetricMonomialExponent m) i = d i := by
  classical
  unfold monomialBlockDegree
  rw [nativeSymmetricMonomialExponent_support, Finset.sum_filter, Finset.sum_sigma,
    Finset.sum_eq_single i]
  · simp only [↓reduceIte,nativeSymmetricMonomialExponent_apply]
    have h := Multiset.toFinsupp_sum_eq (m i : Multiset (α i))
    exact h.trans (m i).property
  · intro j _ hj
    simp [hj]
  · simp

/-- The native monomial words evaluate exactly as the corresponding
monomial in the original coordinates. -/
theorem aeval_nativeSymmetricMonomialExponent {k R : Type*}
    [CommSemiring k] [CommSemiring R] [Algebra k R]
    (x : ∀ i, α i → R) (m : ∀ i, Sym (α i) (d i)) :
    aeval (fun q : Σ i, α i => x q.1 q.2)
      (monomial (nativeSymmetricMonomialExponent m) (1:k)) =
      ∏ i, ((m i : Multiset (α i)).map (x i)).prod := by
  classical
  rw [aeval_monomial,map_one,one_mul]
  change (∏ j ∈ (nativeSymmetricMonomialExponent m).support,
    x j.1 j.2 ^ nativeSymmetricMonomialExponent m j) = _
  rw [nativeSymmetricMonomialExponent_support,Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  have h (s : Multiset (α i)) :
      (∏ j ∈ s.toFinsupp.support, x i j ^ s.toFinsupp j) = (s.map (x i)).prod := by
    rw [← Multiset.toFinsupp_toMultiset s, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
    rw [Finsupp.toMultiset_toFinsupp]
    symm
    exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  simpa only [nativeSymmetricMonomialExponent_apply, Multiset.toFinsupp_apply] using h (m i)

#print axioms nativeSymmetricMonomialExponent_blockDegree
#print axioms aeval_nativeSymmetricMonomialExponent

end GonalityDensity
