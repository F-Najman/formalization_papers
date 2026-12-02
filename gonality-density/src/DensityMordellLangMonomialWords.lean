import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Sort

namespace GonalityDensity

/-- A fixed list enumerating the factors of a multivariate monomial. -/
noncomputable def monomialWord {σ : Type*} (a : σ →₀ ℕ) : List σ := by
  classical
  exact (a.support.toList.map (fun j ↦ List.replicate (a j) j)).flatten

/-- The monomial word evaluates to the expected monomial in any algebra. -/
theorem monomialWord_prod {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x : MvPolynomial σ R →ₐ[R] A) (a : σ →₀ ℕ) :
    ((monomialWord a).map (fun i ↦ x (MvPolynomial.X i))).prod =
      x (MvPolynomial.monomial a 1) := by
  classical
  rw [MvPolynomial.monomial_eq]
  simp only [map_mul, map_one, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod, map_pow]
  unfold monomialWord
  simp only [List.map_flatten, List.prod_flatten, List.map_map, Function.comp_apply,
    List.map_replicate,List.prod_replicate]
  simpa using Finset.prod_map_toList a.support (fun j ↦ x (MvPolynomial.X j) ^ a j)

end GonalityDensity

#print axioms GonalityDensity.monomialWord_prod
