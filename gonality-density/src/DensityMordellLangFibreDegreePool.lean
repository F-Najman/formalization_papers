import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Sym.Card

/-! # Counting affine degree-bounded monomials -/

namespace GonalityDensity

variable {σ : Type*}

/-- Exponents of affine monomials of bounded total degree. -/
def fibreDegreePool (N : ℕ) : Set (σ →₀ ℕ) :=
  {t | t.sum (fun _ a ↦ a) ≤ N}

/-- The degree cutoff bounds any family of distinct monomial rows by the
number of homogeneous monomials of that degree in one extra variable. -/
theorem card_le_choose_of_fibreDegreePool [Fintype σ] {α : Type*} [Fintype α]
    (N : ℕ) (row : α ↪ (σ →₀ ℕ)) (hr : ∀ i, row i ∈ fibreDegreePool N) :
    Fintype.card α ≤ (Fintype.card σ + N).choose N := by
  classical
  let m (i : α) := Finsupp.toMultiset (row i)
  have hm (i : α) : (m i).card ≤ N := by
    change (Finsupp.toMultiset (row i)).card ≤ N
    rw [Finsupp.card_toMultiset]
    exact hr i
  let p (i : α) : Sym (Option σ) N :=
    ⟨(m i).map some + Multiset.replicate (N - (m i).card) none, by
      rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      exact Nat.add_sub_of_le (hm i)⟩
  have hp : Function.Injective p := by
    intro i j h
    apply row.injective
    ext x
    have hh := congrArg (fun z : Sym (Option σ) N ↦ z.val.count (some x)) h
    change ((m i).map some + Multiset.replicate _ none).count (some x) =
      ((m j).map some + Multiset.replicate _ none).count (some x) at hh
    simpa [Multiset.count_map_eq_count' _ _ (Option.some_injective σ), Multiset.count_replicate,
      m, Finsupp.count_toMultiset] using hh
  simpa [Sym.card_sym_eq_choose, Fintype.card_option, Nat.add_right_comm] using
    Fintype.card_le_of_injective p hp

/-- The number of distinct rows on a homogeneous degree layer is bounded
by the number of degree-`N` monomials in the variables. -/
theorem card_le_choose_of_fibreDegreeLayer [Fintype σ] {α : Type*} [Fintype α]
    (N : ℕ) (row : α ↪ (σ →₀ ℕ)) (hr : ∀ i, (row i).sum (fun _ a ↦ a) = N) :
    Fintype.card α ≤ (Fintype.card σ + N - 1).choose N := by
  classical
  let m (i : α) : Sym σ N := ⟨Finsupp.toMultiset (row i), by
    rw [Finsupp.card_toMultiset]
    exact hr i⟩
  have hm : Function.Injective m := by
    intro i j h
    apply row.injective
    ext x
    have hh := congrArg (fun z : Sym σ N ↦ z.val.count x) h
    simpa [m, Finsupp.count_toMultiset] using hh
  simpa only [Sym.card_sym_eq_choose] using Fintype.card_le_of_injective m hm

end GonalityDensity

#print axioms GonalityDensity.card_le_choose_of_fibreDegreePool
#print axioms GonalityDensity.card_le_choose_of_fibreDegreeLayer
