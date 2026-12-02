import DensityMordellLangUniformHomogeneousProjectionLifts
import DensityMordellLangSelectedTraceBounds
import DensityMordellLangSelectedMinimalPolynomial
import TauCeti.RingTheory.MvPolynomial.Ideal

namespace GonalityDensity

open Matrix MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

/-- The selected support can be separated by a bounded polynomial over the
parameter ring, for actual homogeneous cuts with empty projection centre. -/
theorem exists_uniform_homogeneous_selected_minimal_polynomial
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ}
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    ∃ N : ℕ, ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      ∀ S : ℕ, 1 ≤ S → (∀ i, (F i).support.card ≤ S) →
      let K := FractionRing (MvPolynomial (Fin r) k)
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      let A := MvPolynomial σ K ⧸ I
      let B := criticalLowMonomials σ N
      let b := Fintype.card B
      let top := (Fintype.card σ).multichoose (N+1)
      let m := top + B.card
      let e := top * D
      let Q := max 1 (b ^ 2)
      let S' := 2 * ∏ _ : Fin r, (e+1)
      let H := totalWeight k * (Real.log m ! + m * Real.log S) +
        m * Height.logHeightAff (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val)
      ∃ c : σ → ℕ, (∑ j, c j) ≤ Q ∧
        ∀ p : MaximalSpectrum A,
        ∃ G : MvPolynomial (Fin (r+1)) k, G ≠ 0 ∧
          G.degreeOf 0 ≤ b ∧ (∀ t : Fin r, G.degreeOf t.succ ≤ b * e) ∧
          G.logHeight ≤ b * (totalWeight k * Real.log Q + H) +
            totalWeight k * (Real.log b ! + b * (Real.log S' + Real.log 2)) +
            Module.finrank ℚ k * (2 * (b + ∑ _ : Fin r, b * e) : ℕ) * Real.log 2 ∧
          ∀ q : MaximalSpectrum A,
            Ideal.Quotient.mk q.asIdeal
              (Polynomial.aeval (∑ j, (c j : K) • Ideal.Quotient.mk I (X j))
                (normVariableMap (K := K) G)) = 0 ↔ q = p := by
  classical
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  obtain ⟨N,hN⟩ := exists_uniform_homogeneousProjectionMultiplicationLifts (k := k) (K := K) (σ := σ) (r := r) d D hd
  refine ⟨N,?_⟩
  intro F hF hCenter S hS hS' _ I A B b top m e Q S'' H
  let u (j : B) : A := Ideal.Quotient.mk I (monomial j.val 1)
  let x (j : σ) : A := Ideal.Quotient.mk I (X j)
  obtain ⟨δ,M,hu,hδ,hMul,hdeg,hheight⟩ := hN F hF hCenter S hS hS'
  have hδ₀ : δ ≠ 0 := fun h ↦ hδ (by simp [h])
  let π := Fintype.linearCombination K u
  have hπ : Function.Surjective π :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination K u).trans hu)
  letI : Module.Finite K A := Module.Finite.of_surjective π hπ
  have hrank : Module.finrank K A ≤ b := by
    simpa [b] using LinearMap.finrank_le_finrank_of_surjective hπ
  have hQ : max 1 ((Module.finrank K A)^2) ≤ Q :=
    max_le_max le_rfl (Nat.pow_le_pow_left hrank 2)
  let E := weightedAuxiliaryBox (fun _ : Fin r ↦ e)
  let U := Option (σ × B × B) × E
  let v (j : U) := ((j.1).elim δ fun ix ↦ M ix.1 ix.2.1 ix.2.2).coeff j.2.val
  have hv : Height.logHeightAff v ≤ H := hheight (fun j : U ↦ j.2.val) (fun j ↦ j.1)
  have he (f : R) (hf : ∀ t, f.degreeOf t ≤ e) (a : Fin r →₀ ℕ) :
      f.coeff a = 0 ∨ a ∈ E := by
    by_cases h : f.coeff a = 0
    · exact Or.inl h
    · exact Or.inr ((mem_weightedAuxiliaryBox _ _).mpr fun i ↦
        (le_degreeOf_of_mem_support i (mem_support_iff.mpr h)).trans (hf i))
  have hδv (a : Fin r →₀ ℕ) : δ.coeff a = 0 ∨ ∃ j, δ.coeff a = v j :=
    (he δ (fun t ↦ (hdeg t).1) a).imp_right fun h ↦ ⟨(none,⟨a,h⟩),rfl⟩
  have hMv (l : σ) (i j : B) (a : Fin r →₀ ℕ) : (M l i j).coeff a = 0 ∨ ∃ q, (M l i j).coeff a = v q :=
    (he (M l i j) (fun t ↦ (hdeg t).2 l i j) a).imp_right fun h ↦ ⟨(some (l,i,j),⟨a,h⟩),rfl⟩
  obtain ⟨c,hc,hP,hVan,hInj,hP0,hPs,hPH⟩ :=
    exists_bounded_separating_pencil_with_degree_height δ hδ₀ M x
      (Ideal.adjoin_range_quotient_mk_X_eq_top I) u hu hMul
      (fun _ ↦ e) (fun t ↦ (hdeg t).1) (fun t ↦ (hdeg t).2) v hδv hMv
  let T : Matrix B B R := ∑ j, (c j : R) • M j
  let P := (finSuccEquiv k r).symm (T.charpoly.comp (Polynomial.C δ * Polynomial.X))
  let t := ∑ j, (c j : K) • x j
  refine ⟨c,hc.trans hQ,fun p ↦ ?_⟩
  obtain ⟨G,hG,_,_,_,hGD,hGH,hTest⟩ := exists_bounded_selected_minimal_polynomial p t P hP hVan
    (fun q hp h ↦ hp (hInj h))
  have hDeg (j : Fin (r+1)) : G.degreeOf j ≤ P.degreeOf j := by
    simpa only [weightedTotalDegree_piSingle] using hGD (Pi.single j 1)
  have hsum : (∑ j, P.degreeOf j) ≤ b + ∑ a : Fin r, b * e := by
    rw [Fin.sum_univ_succ]
    exact Nat.add_le_add hP0 (Finset.sum_le_sum fun a _ ↦ hPs a)
  refine ⟨G,hG,(hDeg 0).trans hP0,fun j ↦ (hDeg j.succ).trans (hPs j),?_,hTest⟩
  apply hGH.trans
  gcongr
  exact hPH.trans (by gcongr)

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneous_selected_minimal_polynomial
