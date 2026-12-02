import TauCeti.RingTheory.MvPolynomial.WeightedIndex
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Galois.Basic

/-!
# A conjugate product that descends its weighted index

The product of conjugate polynomials is defined over the base field.
At a base-field point its weighted index is the Galois degree times
the index of the original polynomial. The degree grows by the same
factor, as required when passing weighted jets to a norm.
-/

open Finset MvPolynomial
open scoped ENNReal

namespace GonalityDensity

noncomputable section

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]
variable [Fintype (L ≃ₐ[K] L)]

/-- The product of all coefficient conjugates over a finite Galois extension. -/
def conjugateProductPolynomial (P : MvPolynomial σ L) : MvPolynomial σ L :=
  ∏ g : L ≃ₐ[K] L, MvPolynomial.map g.toRingHom P

theorem map_conjugateProductPolynomial (P : MvPolynomial σ L) (g : L ≃ₐ[K] L) :
    MvPolynomial.map g.toRingHom (conjugateProductPolynomial (K := K) P) =
      conjugateProductPolynomial (K := K) P := by
  unfold conjugateProductPolynomial
  rw [map_prod]
  simp only [MvPolynomial.map_map]
  exact Equiv.prod_comp (Equiv.mulLeft g) fun h : L ≃ₐ[K] L => MvPolynomial.map h.toRingHom P

variable [FiniteDimensional K L] [IsGalois K L]

/-- The actual product of conjugates is represented by a polynomial over K. -/
theorem exists_map_eq_conjugateProductPolynomial (P : MvPolynomial σ L) :
    ∃ Q : MvPolynomial σ K, MvPolynomial.map (algebraMap K L) Q =
      conjugateProductPolynomial (K := K) P := by
  classical
  let N := conjugateProductPolynomial (K := K) P
  have h (m : σ →₀ ℕ) : ∃ c : K, algebraMap K L c = N.coeff m := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (N.coeff m)).mpr
    intro g
    have hg := congrArg (fun Q : MvPolynomial σ L => Q.coeff m)
      (map_conjugateProductPolynomial P g)
    rw [MvPolynomial.coeff_map] at hg
    exact hg
  choose c hc using h
  refine ⟨∑ m ∈ N.support, MvPolynomial.monomial m (c m), ?_⟩
  simpa only [map_sum, MvPolynomial.map_monomial, hc] using N.as_sum.symm

omit [FiniteDimensional K L] [IsGalois K L] in
/-- At a rational center, every conjugate has the same weighted index. -/
theorem weightedIndex_conjugateProductPolynomial (P : MvPolynomial σ L) (r : σ → ℕ) (x : σ → K) :
    MvPolynomial.weightedIndex r (fun i => algebraMap K L (x i)) (conjugateProductPolynomial (K := K) P) =
      Fintype.card (L ≃ₐ[K] L) • MvPolynomial.weightedIndex r (fun i => algebraMap K L (x i)) P := by
  rw [conjugateProductPolynomial, MvPolynomial.weightedIndex_prod]
  have h (g : L ≃ₐ[K] L) :
      MvPolynomial.weightedIndex r (fun i => algebraMap K L (x i)) (MvPolynomial.map g.toRingHom P) =
        MvPolynomial.weightedIndex r (fun i => algebraMap K L (x i)) P := by
    have hMap := MvPolynomial.weightedIndex_map g.toRingHom g.injective r
      (fun i => algebraMap K L (x i)) P
    have hFixed : (fun i => g.toRingHom (algebraMap K L (x i))) =
        fun i => algebraMap K L (x i) := funext fun i => g.commutes (x i)
    rw [hFixed] at hMap
    exact hMap
  simp only [h, Finset.sum_const, Finset.card_univ]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem degreeOf_conjugateProductPolynomial_le (P : MvPolynomial σ L) (i : σ) :
    (conjugateProductPolynomial (K := K) P).degreeOf i ≤
      Fintype.card (L ≃ₐ[K] L) * P.degreeOf i := by
  rw [conjugateProductPolynomial]
  calc
    _ ≤ ∑ g : L ≃ₐ[K] L, (MvPolynomial.map g.toRingHom P).degreeOf i :=
      MvPolynomial.degreeOf_prod_le _ _ _
    _ ≤ ∑ _g : L ≃ₐ[K] L, P.degreeOf i :=
      Finset.sum_le_sum fun g _ => MvPolynomial.degreeOf_map_le g.toRingHom P i
    _ = _ := by simp

/-- Descend a polynomial together with the weight-index and degree
comparisons for the same representative. -/
theorem exists_conjugateProduct_with_weightedIndex (P : MvPolynomial σ L) (r : σ → ℕ) (x : σ → K) :
    ∃ Q : MvPolynomial σ K, MvPolynomial.map (algebraMap K L) Q =
        conjugateProductPolynomial (K := K) P ∧
      MvPolynomial.weightedIndex r x Q = Fintype.card (L ≃ₐ[K] L) •
        MvPolynomial.weightedIndex r (fun i => algebraMap K L (x i)) P ∧
      ∀ i, Q.degreeOf i ≤ Fintype.card (L ≃ₐ[K] L) * P.degreeOf i := by
  obtain ⟨Q, hQ⟩ := exists_map_eq_conjugateProductPolynomial (K := K) P
  have hAlg : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  refine ⟨Q, hQ, ?_, fun i => ?_⟩
  · rw [← MvPolynomial.weightedIndex_map (algebraMap K L) hAlg r x Q, hQ]
    exact weightedIndex_conjugateProductPolynomial P r x
  · have hDegree : (MvPolynomial.map (algebraMap K L) Q).degreeOf i = Q.degreeOf i := by
      unfold MvPolynomial.degreeOf
      rw [MvPolynomial.degrees_map_of_injective Q hAlg]
    rw [← hDegree, hQ]
    exact degreeOf_conjugateProductPolynomial_le P i

end
end GonalityDensity

#print axioms GonalityDensity.exists_conjugateProduct_with_weightedIndex
