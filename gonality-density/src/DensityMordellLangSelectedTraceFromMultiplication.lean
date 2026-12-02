import DensityMordellLangSelectedTraceEquation
import DensityMordellLangGenericSeparatorResidues
import DensityMordellLangScaledMultiplicationEliminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

/-- Starting with the actual multiplication lifts, one bounded integer
linear form and a factor of its determinant pencil suffice for exact
tests on any one selected generic residue. -/
theorem exists_bounded_separating_pencil_of_multiplication_lifts
    {k A I σ : Type*} [Field k] [NumberField k] {n : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A]
    [Fintype I] [DecidableEq I] [Fintype σ]
    (δ : MvPolynomial (Fin n) k) (hδ : δ ≠ 0)
    (M : σ → Matrix I I (MvPolynomial (Fin n) k)) (x : σ → A)
    (hx : Algebra.adjoin (FractionRing (MvPolynomial (Fin n) k)) (Set.range x) = ⊤)
    (u : I → A)
    (hu : Submodule.span (FractionRing (MvPolynomial (Fin n) k)) (Set.range u) = ⊤)
    (hM : let K := FractionRing (MvPolynomial (Fin n) k)
      let a := algebraMap (MvPolynomial (Fin n) k) K
      ∀ l j, (a δ) • (x l * u j) = ∑ i, (a (M l i j)) • u i) :
    let R := MvPolynomial (Fin n) k
    let K := FractionRing R
    ∃ c : σ → ℕ, (∑ j, c j) ≤ (Module.finrank K A)^2 ∧
      let t := ∑ j, (c j : K) • x j
      let T := ∑ j, (c j : R) • M j
      let P := (finSuccEquiv k n).symm
        (T.charpoly.comp (Polynomial.C δ * Polynomial.X))
      P ≠ 0 ∧ Polynomial.aeval t (normVariableMap (K := K) P) = 0 ∧
        Function.Injective (fun p : MaximalSpectrum A ↦ minpoly K (Ideal.Quotient.mk p.asIdeal t)) := by
  intro R K
  classical
  obtain ⟨c,hc,hsep⟩ := exists_bounded_generic_separator (L := AlgebraicClosure K) x hx
  refine ⟨c,hc,?_⟩
  intro t T P
  let a := algebraMap R K
  have ht := residue_minpoly_injective_of_geometric_separator t hsep
  have hT (j : I) : a δ • (t * u j) = ∑ i, a (T i j) • u i := by
    calc
      _ = ∑ l, (c l : K) • (a δ • (x l * u j)) := by
        dsimp only [t]
        simp only [Finset.sum_mul, Finset.smul_sum, Algebra.smul_mul_assoc]
        apply Finset.sum_congr rfl
        intro l _
        rw [smul_comm]
      _ = ∑ l, ∑ i, ((c l : K) * a (M l i j)) • u i := by
        apply Finset.sum_congr rfl
        intro l _
        rw [show a δ • (x l * u j) = ∑ i, a (M l i j) • u i from hM l j,
          Finset.smul_sum]
        simp only [smul_smul]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_smul]
        congr 1
        simp only [T, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          map_sum, map_mul, map_natCast]
  obtain ⟨hP,hVan⟩ := scaled_multiplication_eliminant_of_spanning δ hδ T t u hu hT
  exact ⟨hP,hVan,ht⟩

theorem exists_selected_trace_equation_of_multiplication_lifts
    {k A I σ : Type*} [Field k] [NumberField k] {n : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A]
    [Fintype I] [DecidableEq I] [Fintype σ]
    (p : MaximalSpectrum A) (δ : MvPolynomial (Fin n) k) (hδ : δ ≠ 0)
    (M : σ → Matrix I I (MvPolynomial (Fin n) k)) (x : σ → A)
    (hx : Algebra.adjoin (FractionRing (MvPolynomial (Fin n) k)) (Set.range x) = ⊤)
    (u : I → A)
    (hu : Submodule.span (FractionRing (MvPolynomial (Fin n) k)) (Set.range u) = ⊤)
    (hM : let K := FractionRing (MvPolynomial (Fin n) k)
      let a := algebraMap (MvPolynomial (Fin n) k) K
      ∀ l j, (a δ) • (x l * u j) = ∑ i, (a (M l i j)) • u i) :
    let R := MvPolynomial (Fin n) k
    let K := FractionRing R
    ∃ c : σ → ℕ, (∑ j, c j) ≤ (Module.finrank K A)^2 ∧
      let t := ∑ j, (c j : K) • x j
      let T := ∑ j, (c j : R) • M j
      let P := (finSuccEquiv k n).symm
        (T.charpoly.comp (Polynomial.C δ * Polynomial.X))
      ∃ F : MvPolynomial (Fin (n+1)) k,
        F ≠ 0 ∧ F ∣ P ∧
        (∀ w : Fin (n+1) → ℕ, F.weightedTotalDegree w ≤ P.weightedTotalDegree w) ∧
        F.logHeight ≤ P.logHeight +
          Module.finrank ℚ k * (2 * ∑ j, P.degreeOf j : ℕ) * Real.log 2 ∧
        ∀ z : A, Ideal.Quotient.mk p.asIdeal z = 0 ↔
          ∀ i, Algebra.trace K A (Polynomial.aeval t (normVariableMap (K := K) F) * z * u i) = 0 := by
  intro R K
  obtain ⟨c,hc,hP,hVan,ht⟩ :=
    exists_bounded_separating_pencil_of_multiplication_lifts δ hδ M x hx u hu hM
  refine ⟨c,hc,?_⟩
  intro t T P
  exact exists_bounded_multiplier_for_selected_trace_tests p t P hP hVan
    (fun q hq ↦ ht.ne hq) u hu

end GonalityDensity

#print axioms GonalityDensity.exists_selected_trace_equation_of_multiplication_lifts

#print axioms GonalityDensity.exists_bounded_separating_pencil_of_multiplication_lifts
