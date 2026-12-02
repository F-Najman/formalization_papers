import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import DensityMordellLangSelectedArtinTraceTests

open Matrix

namespace GonalityDensity

variable {K A I B W : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [Module.Finite K A] [Fintype I] [DecidableEq I] [Fintype W]

/-- Matrices for multiplication by scaled elements give denominator-free
trace rows for relations in a chosen generic residue. The same scale is
used for all the words in a row. -/
theorem sum_eq_zero_at_component_iff_traceMatrix_rows_of_exact_test
    (p : MaximalSpectrum A) (C : A)
    (u : B → A)
    (hExact : ∀ x : A, Ideal.Quotient.mk p.asIdeal x = 0 ↔
      ∀ i, Algebra.trace K A (C * x * u i) = 0)
    (b : Module.Basis I K A) (w : W → A)
    (d₀ d₁ : K) (d₂ : B → K) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0)
    (h₂ : ∀ i, d₂ i ≠ 0) (a : W → K) :
    let T z := LinearMap.toMatrix b b (Algebra.lmul K A z)
    Ideal.Quotient.mk p.asIdeal (∑ j, a j • w j) = 0 ↔
      ∀ i, (∑ j, a j * (T (d₀ • C) * T (d₁ • w j) * T (d₂ i • u i)).trace) = 0 := by
  intro T
  have htrace (z : A) : (T z).trace = Algebra.trace K A z := by
    exact (Algebra.trace_eq_matrix_trace b z).symm
  let L : A →ₐ[K] Matrix I I K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K A)
  have hmul (z₁ z₂ : A) : T z₁ * T z₂ = T (z₁ * z₂) := (L.map_mul z₁ z₂).symm
  have hh (i : B) : (∑ j, a j * (T (d₀ • C) * T (d₁ • w j) * T (d₂ i • u i)).trace) =
      (d₀ * d₁ * d₂ i) * Algebra.trace K A (C * (∑ j, a j • w j) * u i) := by
    calc
      _ = ∑ j, (d₀ * d₁ * d₂ i) * Algebra.trace K A (C * (a j • w j) * u i) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hmul, hmul, htrace]
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul,
          smul_eq_mul]
        ring
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
  rw [hExact]
  simp only [hh, mul_eq_zero, mul_ne_zero (mul_ne_zero h₀ h₁) (h₂ _), false_or]

/-- Matrices for multiplication by scaled elements give denominator-free
trace rows for relations in a chosen generic residue. The same scale is
used for all the words in a row. -/
theorem sum_eq_zero_at_component_iff_traceMatrix_rows
    (p : MaximalSpectrum A) (C : A)
    (hC : Ideal.Quotient.mk p.asIdeal C ≠ 0)
    (hC' : ∀ q : MaximalSpectrum A, q ≠ p → Ideal.Quotient.mk q.asIdeal C = 0)
    (u : B → A) (hu : Submodule.span K (Set.range u) = ⊤)
    (b : Module.Basis I K A) (w : W → A)
    (d₀ d₁ : K) (d₂ : B → K) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0)
    (h₂ : ∀ i, d₂ i ≠ 0) (a : W → K) :
    let T z := LinearMap.toMatrix b b (Algebra.lmul K A z)
    Ideal.Quotient.mk p.asIdeal (∑ j, a j • w j) = 0 ↔
      ∀ i, (∑ j, a j * (T (d₀ • C) * T (d₁ • w j) * T (d₂ i • u i)).trace) = 0 := by
  exact sum_eq_zero_at_component_iff_traceMatrix_rows_of_exact_test p C u
    (eq_zero_at_artin_component_iff_trace_tests p C hC hC' u hu)
    b w d₀ d₁ d₂ h₀ h₁ h₂ a

end GonalityDensity

#print axioms GonalityDensity.sum_eq_zero_at_component_iff_traceMatrix_rows
