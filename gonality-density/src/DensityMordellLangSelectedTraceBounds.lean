import DensityMordellLangSelectedTraceFromMultiplication
import DensityMordellLangScaledEliminantDegree
import DensityMordellLangScaledEliminantHeight
import DensityMordellLangMultiplicationLinearCombinationHeight

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

/-- Uniform arithmetic bounds for the polynomial multiplier in the exact
selected-residue tests. The height term is linear in the joint affine
height of the common denominator and the original multiplication lifts. -/
theorem exists_bounded_selected_trace_equation_of_multiplication_lifts
    {k A I σ U : Type*} [Field k] [NumberField k] {n : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A]
    [Fintype I] [DecidableEq I] [Fintype σ] [Finite U]
    (p : MaximalSpectrum A) (δ : MvPolynomial (Fin n) k) (hδ : δ ≠ 0)
    (M : σ → Matrix I I (MvPolynomial (Fin n) k)) (x : σ → A)
    (hx : Algebra.adjoin (FractionRing (MvPolynomial (Fin n) k)) (Set.range x) = ⊤)
    (u : I → A)
    (hu : Submodule.span (FractionRing (MvPolynomial (Fin n) k)) (Set.range u) = ⊤)
    (hM : let K := FractionRing (MvPolynomial (Fin n) k)
      let a := algebraMap (MvPolynomial (Fin n) k) K
      ∀ l j, (a δ) • (x l * u j) = ∑ i, (a (M l i j)) • u i)
    (D : Fin n → ℕ) (hδD : ∀ a, δ.degreeOf a ≤ D a)
    (hMD : ∀ a l i j, (M l i j).degreeOf a ≤ D a)
    (v : U → k) (hδv : ∀ a, δ.coeff a = 0 ∨ ∃ j, δ.coeff a = v j)
    (hMv : ∀ l i j a, (M l i j).coeff a = 0 ∨ ∃ s, (M l i j).coeff a = v s) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    let d := Fintype.card I
    let Q := max 1 ((Module.finrank K A)^2)
    let S := 2 * ∏ a : Fin n, (D a + 1)
    ∃ c : σ → ℕ, (∑ j, c j) ≤ Q ∧
      ∃ F : MvPolynomial (Fin (n+1)) k, F ≠ 0 ∧
        F.degreeOf 0 ≤ d ∧ (∀ a : Fin n, F.degreeOf a.succ ≤ d * D a) ∧
        F.logHeight ≤ d * (totalWeight k * Real.log Q + Height.logHeightAff v) +
          totalWeight k * (Real.log d ! + d * (Real.log S + Real.log 2)) +
          Module.finrank ℚ k * (2 * (d + ∑ a : Fin n, d * D a) : ℕ) * Real.log 2 ∧
        ∀ z : A, Ideal.Quotient.mk p.asIdeal z = 0 ↔
          ∀ i, Algebra.trace K A (Polynomial.aeval (∑ j, (c j : K) • x j)
            (normVariableMap (K := K) F) * z * u i) = 0 := by
  intro K d Q S
  classical
  obtain ⟨c,hc,F,hF,_,hFdeg,hFheight,hFtest⟩ :=
    exists_selected_trace_equation_of_multiplication_lifts p δ hδ M x hx u hu hM
  have hc' : (∑ j, c j) ≤ Q := hc.trans (le_max_right _ _)
  let R := MvPolynomial (Fin n) k
  let T : Matrix I I R := ∑ j, (c j : R) • M j
  let P := (finSuccEquiv k n).symm (T.charpoly.comp (Polynomial.C δ * Polynomial.X))
  have hT (i j : I) : T i j = ∑ l, C (c l : k) * M l i j := by
    simp [T, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hTD (a : Fin n) (i j : I) : (T i j).degreeOf a ≤ D a := by
    rw [hT]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro l _
    exact (degreeOf_C_mul_le _ _ _).trans (hMD a l i j)
  obtain ⟨hp0,hps⟩ := scaled_multiplication_eliminant_degreeOf_le δ T D hδD hTD
  let V := Option (I × I) × (weightedAuxiliaryBox D)
  let y (j : V) := (j.1.elim δ (fun p ↦ T p.1 p.2)).coeff j.2.val
  have hhy : Height.logHeightAff y ≤ totalWeight k * Real.log Q + Height.logHeightAff v := by
    have hh := logHeightAff_linear_combination_multiplication_coefficients_le δ M v hδv hMv
      c Q (le_max_left _ _) hc' (fun j : V ↦ j.1) (fun j ↦ j.2.val)
    simpa only [y,hT] using hh
  have he (f : R) (hf : ∀ a, f.degreeOf a ≤ D a) (a : Fin n →₀ ℕ) :
      f.coeff a = 0 ∨ a ∈ weightedAuxiliaryBox D := by
    by_cases h : f.coeff a = 0
    · exact Or.inl h
    · exact Or.inr ((mem_weightedAuxiliaryBox _ _).mpr fun i ↦
        (le_degreeOf_of_mem_support i (mem_support_iff.mpr h)).trans (hf i))
  have hδy (a : Fin n →₀ ℕ) : δ.coeff a = 0 ∨ ∃ i, δ.coeff a = y i :=
    (he δ hδD a).imp_right fun h ↦ ⟨(none,⟨a,h⟩),rfl⟩
  have hTy (i j : I) (a : Fin n →₀ ℕ) : (T i j).coeff a = 0 ∨ ∃ u, (T i j).coeff a = y u :=
    (he (T i j) (fun a ↦ hTD a i j) a).imp_right fun h ↦ ⟨(some (i,j),⟨a,h⟩),rfl⟩
  have hS : 1 ≤ S := by
    have hh : 1 ≤ ∏ a : Fin n, (D a + 1) := one_le_prod' (fun a _ ↦ by omega)
    dsimp [S]
    omega
  have hPh := logHeight_scaled_multiplication_eliminant_le δ T y hδy hTy S hS
    (support_card_scaled_multiplication_pencil_entry_le δ T D hδD hTD)
  have heq (j : Fin (n+1)) : F.degreeOf j ≤ P.degreeOf j := by
    simpa only [weightedTotalDegree_piSingle] using hFdeg (Pi.single j 1)
  have hsum : (∑ j, P.degreeOf j) ≤ d + ∑ a : Fin n, d * D a := by
    rw [Fin.sum_univ_succ]
    exact Nat.add_le_add hp0 (Finset.sum_le_sum fun a _ ↦ hps a)
  refine ⟨c,hc',F,hF,(heq 0).trans hp0,fun a ↦ (heq a.succ).trans (hps a),?_,hFtest⟩
  exact hFheight.trans (by gcongr; exact hPh.trans (by gcongr <;> first | exact hhy | rfl))

/-- The actual separating characteristic pencil itself, before taking
either the chosen component factor or its complement, has uniform bounds. -/
theorem exists_bounded_separating_pencil_with_degree_height
    {k A I σ U : Type*} [Field k] [NumberField k] {n : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A]
    [Fintype I] [DecidableEq I] [Fintype σ] [Finite U]
    (δ : MvPolynomial (Fin n) k) (hδ : δ ≠ 0)
    (M : σ → Matrix I I (MvPolynomial (Fin n) k)) (x : σ → A)
    (hx : Algebra.adjoin (FractionRing (MvPolynomial (Fin n) k)) (Set.range x) = ⊤)
    (u : I → A)
    (hu : Submodule.span (FractionRing (MvPolynomial (Fin n) k)) (Set.range u) = ⊤)
    (hM : let K := FractionRing (MvPolynomial (Fin n) k)
      let a := algebraMap (MvPolynomial (Fin n) k) K
      ∀ l j, (a δ) • (x l * u j) = ∑ i, (a (M l i j)) • u i)
    (D : Fin n → ℕ) (hδD : ∀ a, δ.degreeOf a ≤ D a)
    (hMD : ∀ a l i j, (M l i j).degreeOf a ≤ D a)
    (v : U → k) (hδv : ∀ a, δ.coeff a = 0 ∨ ∃ j, δ.coeff a = v j)
    (hMv : ∀ l i j a, (M l i j).coeff a = 0 ∨ ∃ s, (M l i j).coeff a = v s) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    let d := Fintype.card I
    let Q := max 1 ((Module.finrank K A)^2)
    let S := 2 * ∏ a : Fin n, (D a + 1)
    ∃ c : σ → ℕ, (∑ j, c j) ≤ Q ∧
      let R := MvPolynomial (Fin n) k
      let t := ∑ j, (c j : K) • x j
      let T := ∑ j, (c j : R) • M j
      let P := (finSuccEquiv k n).symm (T.charpoly.comp (Polynomial.C δ * Polynomial.X))
      P ≠ 0 ∧ Polynomial.aeval t (normVariableMap (K := K) P) = 0 ∧
        Function.Injective (fun p : MaximalSpectrum A ↦ minpoly K (Ideal.Quotient.mk p.asIdeal t)) ∧
        P.degreeOf 0 ≤ d ∧ (∀ a : Fin n, P.degreeOf a.succ ≤ d * D a) ∧
        P.logHeight ≤ d * (totalWeight k * Real.log Q + Height.logHeightAff v) +
          totalWeight k * (Real.log d ! + d * (Real.log S + Real.log 2)) := by
  intro K d Q S
  classical
  obtain ⟨c,hc,hP,hVan,ht⟩ :=
    exists_bounded_separating_pencil_of_multiplication_lifts δ hδ M x hx u hu hM
  have hc' : (∑ j, c j) ≤ Q := hc.trans (le_max_right _ _)
  let R := MvPolynomial (Fin n) k
  let T : Matrix I I R := ∑ j, (c j : R) • M j
  let P := (finSuccEquiv k n).symm (T.charpoly.comp (Polynomial.C δ * Polynomial.X))
  have hT (i j : I) : T i j = ∑ l, C (c l : k) * M l i j := by
    simp [T, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hTD (a : Fin n) (i j : I) : (T i j).degreeOf a ≤ D a := by
    rw [hT]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro l _
    exact (degreeOf_C_mul_le _ _ _).trans (hMD a l i j)
  obtain ⟨hp0,hps⟩ := scaled_multiplication_eliminant_degreeOf_le δ T D hδD hTD
  let V := Option (I × I) × (weightedAuxiliaryBox D)
  let y (j : V) := (j.1.elim δ (fun p ↦ T p.1 p.2)).coeff j.2.val
  have hhy : Height.logHeightAff y ≤ totalWeight k * Real.log Q + Height.logHeightAff v := by
    have hh := logHeightAff_linear_combination_multiplication_coefficients_le δ M v hδv hMv
      c Q (le_max_left _ _) hc' (fun j : V ↦ j.1) (fun j ↦ j.2.val)
    simpa only [y,hT] using hh
  have he (f : R) (hf : ∀ a, f.degreeOf a ≤ D a) (a : Fin n →₀ ℕ) :
      f.coeff a = 0 ∨ a ∈ weightedAuxiliaryBox D := by
    by_cases h : f.coeff a = 0
    · exact Or.inl h
    · exact Or.inr ((mem_weightedAuxiliaryBox _ _).mpr fun i ↦
        (le_degreeOf_of_mem_support i (mem_support_iff.mpr h)).trans (hf i))
  have hδy (a : Fin n →₀ ℕ) : δ.coeff a = 0 ∨ ∃ i, δ.coeff a = y i :=
    (he δ hδD a).imp_right fun h ↦ ⟨(none,⟨a,h⟩),rfl⟩
  have hTy (i j : I) (a : Fin n →₀ ℕ) : (T i j).coeff a = 0 ∨ ∃ u, (T i j).coeff a = y u :=
    (he (T i j) (fun a ↦ hTD a i j) a).imp_right fun h ↦ ⟨(some (i,j),⟨a,h⟩),rfl⟩
  have hS : 1 ≤ S := by
    have hh : 1 ≤ ∏ a : Fin n, (D a + 1) := one_le_prod' (fun a _ ↦ by omega)
    dsimp [S]
    omega
  have hPh := logHeight_scaled_multiplication_eliminant_le δ T y hδy hTy S hS
    (support_card_scaled_multiplication_pencil_entry_le δ T D hδD hTD)
  refine ⟨c,hc',hP,hVan,ht,hp0,hps,?_⟩
  apply hPh.trans
  gcongr


end GonalityDensity

#print axioms GonalityDensity.exists_bounded_selected_trace_equation_of_multiplication_lifts

#print axioms GonalityDensity.exists_bounded_separating_pencil_with_degree_height
