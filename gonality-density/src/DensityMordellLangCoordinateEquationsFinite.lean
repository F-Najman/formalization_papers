import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Finiteness of cut algebras with univariate coordinate equations -/

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

variable {k σ : Type*} [Field k] [Finite σ]

/-- A quotient of a finite-variable polynomial algebra is finite over its coefficient field
if every coordinate satisfies a nonzero univariate polynomial in the quotient. -/
theorem moduleFinite_of_coordinate_annihilators (I : Ideal (MvPolynomial σ k))
    (hg : ∀ i : σ, ∃ g : k[X], g ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) g ∈ I) :
    Module.Finite k (MvPolynomial σ k ⧸ I) := by
  let A := MvPolynomial σ k ⧸ I
  let π := Ideal.Quotient.mkₐ k I
  let x (i : σ) : A := π (MvPolynomial.X i)
  have hx (i : σ) : IsIntegral k (x i) := by
    obtain ⟨g, hg₀, hgI⟩ := hg i
    have h₀ : Polynomial.aeval (x i) g = 0 := by
      rw [show x i = π (MvPolynomial.X i) from rfl, Polynomial.aeval_algHom_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hgI
    refine ⟨g * Polynomial.C (g.leadingCoeff)⁻¹, Polynomial.monic_mul_leadingCoeff_inv hg₀, ?_⟩
    change Polynomial.aeval (x i) (g * Polynomial.C (g.leadingCoeff)⁻¹) = 0
    rw [map_mul, h₀, zero_mul]
  have hEval : MvPolynomial.aeval (R := k) x = π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
  have hTop : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, hEval]
    apply top_unique
    intro a _
    exact Ideal.Quotient.mk_surjective a
  have hFin : Module.Finite k (Algebra.adjoin k (Set.range x)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range x)
      (by rintro _ ⟨i, rfl⟩; exact hx i)
  exact Module.Finite.equiv
    (((Algebra.adjoin k (Set.range x)).equivOfEq ⊤ hTop).trans Subalgebra.topEquiv).toLinearEquiv

/-- Every prime containing a cut ideal with nonzero univariate coordinate equations is maximal. -/
theorem isMaximal_of_le_coordinate_annihilators (I q : Ideal (MvPolynomial σ k))
    [q.IsPrime] (hIq : I ≤ q)
    (hg : ∀ i : σ, ∃ g : k[X], g ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) g ∈ I) :
    q.IsMaximal := by
  let A := MvPolynomial σ k ⧸ q
  have : Module.Finite k A := moduleFinite_of_coordinate_annihilators q
    (by intro i; obtain ⟨g, hg₀, hgI⟩ := hg i; exact ⟨g, hg₀, hIq hgI⟩)
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact Ideal.Quotient.maximal_of_isField q (IsArtinianRing.isField_of_isDomain A)

end GonalityDensity

#print axioms GonalityDensity.moduleFinite_of_coordinate_annihilators
#print axioms GonalityDensity.isMaximal_of_le_coordinate_annihilators
