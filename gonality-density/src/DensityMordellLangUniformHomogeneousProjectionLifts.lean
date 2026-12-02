import DensityMordellLangUniversalCenterLayer
import DensityMordellLangCriticalLayerMultiplicationHeight

/-! # Uniform Cramer bounds for homogeneous projections with empty centre -/

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues
open scoped Nat

variable {k K σ ι : Type*} [Field k] [NumberField k] [Field K]
  [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ}
  [Algebra (MvPolynomial (Fin r) k) K]

/-- Every homogeneous projection with empty centre admits one uniform low
monomial space and uniformly bounded rational multiplication lifts on it.
The formulas use only the original cut coefficients and fixed structural
monomials. They act exactly on the whole finite scheme quotient. -/
theorem exists_uniform_homogeneousProjectionMultiplicationLifts_at_cutoff
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) (N : ℕ)
    (hN : ∀ g : ι → MvPolynomial σ k, (∀ i, (g i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤ (Ideal.span (Set.range g)).radical →
      ∀ p : MvPolynomial σ k, p.IsHomogeneous (N+1) → p ∈ Ideal.span (Set.range g)) :
    ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      ∀ S : ℕ, 1 ≤ S → (∀ i, (F i).support.card ≤ S) →
      let R := MvPolynomial (Fin r) k
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      let B := criticalLowMonomials σ N
      let u (j : B) : MvPolynomial σ K ⧸ I := Ideal.Quotient.mk I (monomial j.val 1)
      let nTop := (Fintype.card σ).multichoose (N+1)
      let m := nTop + B.card
      ∃ (δ : R) (M : σ → Matrix B B R),
        Submodule.span K (Set.range u) = ⊤ ∧ algebraMap R K δ ≠ 0 ∧
        (∀ v j, algebraMap R K δ • (Ideal.Quotient.mk I (X v) * u j) =
          ∑ i : B, algebraMap R K (M v i j) • u i) ∧
        (∀ t, δ.degreeOf t ≤ nTop * D ∧ ∀ v i j, (M v i j).degreeOf t ≤ nTop * D) ∧
        ∀ {U : Type*} [Finite U] (a : U → Fin r →₀ ℕ) (pick : U → Option (σ × B × B)),
          Height.logHeightAff (fun u ↦ ((pick u).elim δ (fun b ↦ M b.1 b.2.1 b.2.2)).coeff (a u)) ≤
            totalWeight k * (Real.log m ! + m * Real.log S) +
              m * Height.logHeightAff
                (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val) := by
  classical
  intro F hF hCenter S hS hS' R I B u nTop m
  have hc (i : ι) : (homogeneousProjectionCenterCut (F i)).IsHomogeneous (d i) :=
    homogeneousProjectionCenterCut_isHomogeneous (hF i)
  have hTop := homogeneousProjection_genericLayer_of_center (K := K) F d (N+1) hF
    (hN _ hc hCenter)
  obtain ⟨s,row,_,hCard,_,hSpan,hcert⟩ :=
    exists_criticalLayer_multiplication_lifts F d N
      (fun i ↦ totalDegree_parameterFibreEquation_le_of_Homogeneous (K := K) (hF i)) hTop
  let P : s ⊕ B → MvPolynomial (σ ⊕ Fin r) k := Sum.elim (fun t ↦ F t.val.1) (fun _ ↦ 1)
  let sh : s ⊕ B → σ →₀ ℕ := Sum.elim (fun t ↦ t.val.2) (fun j ↦ j.val)
  let δ := (macaulayMatrix P row sh).det
  let M (v : σ) : Matrix B B R := fun i j ↦
    (macaulayMatrix (Function.update P (.inr i) (X (.inl v))) row
      (Function.update sh (.inr i) j.val)).det
  change algebraMap R K δ ≠ 0 ∧ _ at hcert
  refine ⟨δ,M,hSpan,hcert.1,hcert.2,?_,?_⟩
  · intro t
    have hc (i : ι) : (F i).degreeOf (.inr t) ≤ D :=
      (degreeOf_le_totalDegree _ _).trans ((hF i).totalDegree_le.trans (hd i))
    have hsum : ∑ a : s, (F a.val.1).degreeOf (.inr t) ≤ nTop * D := by
      calc _ ≤ ∑ _ : s, D := sum_le_sum (fun a _ ↦ hc a.val.1)
           _ = _ := by simp [nTop,hCard]
    refine ⟨?_,fun v i j ↦ ?_⟩
    · refine (macaulay_det_degreeOf P row sh t).trans ?_
      rw [Fintype.sum_sum_type]
      simpa [P] using hsum
    · exact (criticalLayer_multiplicationNumerators_degreeOf_le F N s row v i j t).trans hsum
  · intro U _ a pick
    have hcard : s.card = nTop := hCard
    have hh := criticalLayer_multiplicationCramerHeight F N s row S hS hS' a pick
    rw [hcard] at hh
    convert hh using 1
    congr 1
    funext j
    cases pick j <;> rfl

theorem exists_uniform_homogeneousProjectionMultiplicationLifts
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    ∃ N : ℕ, ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      ∀ S : ℕ, 1 ≤ S → (∀ i, (F i).support.card ≤ S) →
      let R := MvPolynomial (Fin r) k
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      let B := criticalLowMonomials σ N
      let u (j : B) : MvPolynomial σ K ⧸ I := Ideal.Quotient.mk I (monomial j.val 1)
      let nTop := (Fintype.card σ).multichoose (N+1)
      let m := nTop + B.card
      ∃ (δ : R) (M : σ → Matrix B B R),
        Submodule.span K (Set.range u) = ⊤ ∧ algebraMap R K δ ≠ 0 ∧
        (∀ v j, algebraMap R K δ • (Ideal.Quotient.mk I (X v) * u j) =
          ∑ i : B, algebraMap R K (M v i j) • u i) ∧
        (∀ t, δ.degreeOf t ≤ nTop * D ∧ ∀ v i j, (M v i j).degreeOf t ≤ nTop * D) ∧
        ∀ {U : Type*} [Finite U] (a : U → Fin r →₀ ℕ) (pick : U → Option (σ × B × B)),
          Height.logHeightAff (fun u ↦ ((pick u).elim δ (fun b ↦ M b.1 b.2.1 b.2.2)).coeff (a u)) ≤
            totalWeight k * (Real.log m ! + m * Real.log S) +
              m * Height.logHeightAff
                (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val) := by
  obtain ⟨N,hN⟩ := exists_uniform_homogeneousCenterLayer (k := k) (σ := σ) d
  exact ⟨N,exists_uniform_homogeneousProjectionMultiplicationLifts_at_cutoff (k := k) (σ := σ) (K := K) (r := r) d D hd N hN⟩

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneousProjectionMultiplicationLifts
