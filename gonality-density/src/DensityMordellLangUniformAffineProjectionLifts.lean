import DensityMordellLangUniformHomogeneousProjectionLifts

/-! # Projection multiplication on an inhomogeneous chart -/

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues
open scoped Nat

variable {k K σ ι : Type*} [Field k] [NumberField k] [Field K]
  [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ}
  [Algebra (MvPolynomial (Fin r) k) K]

/-- View the parameter-fibre substitution as a ring homomorphism. -/
private noncomputable def parameterFibreRingHom :
    MvPolynomial (σ ⊕ Fin r) k →+* MvPolynomial σ K :=
  (MvPolynomial.map (algebraMap (MvPolynomial (Fin r) k) K)).comp
    (MvPolynomial.sumAlgEquiv k σ (Fin r)).toRingEquiv.toRingHom

omit [NumberField k] [Fintype σ] [DecidableEq σ] in
/-- Substituting parameter values cannot increase total degree in the
remaining variables, even for an inhomogeneous equation. -/
theorem totalDegree_parameterFibreEquation_le
    (F : MvPolynomial (σ ⊕ Fin r) k) :
    (parameterFibreEquation (K := K) F).totalDegree ≤ F.totalDegree := by
  let f : MvPolynomial (σ ⊕ Fin r) k →+* MvPolynomial σ K := parameterFibreRingHom
  have he : f F = ∑ i ∈ Finset.range (F.totalDegree+1), f (homogeneousComponent i F) := by
    rw [← map_sum, sum_homogeneousComponent]
  change (f F).totalDegree ≤ F.totalDegree
  rw [he]
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_parameterFibreEquation_le_of_Homogeneous (K := K)
    (homogeneousComponent_isHomogeneous i F)).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))

omit [NumberField k] [Fintype σ] [DecidableEq σ] in
/-- The top fibre piece is computed from just the top homogeneous piece
of the original possibly inhomogeneous equation. -/
theorem homogeneousComponent_parameterFibreEquation_of_degree_le
    (F : MvPolynomial (σ ⊕ Fin r) k) (d : ℕ) (hF : F.totalDegree ≤ d) :
    homogeneousComponent d (parameterFibreEquation (K := K) F) =
      homogeneousComponent d (parameterFibreEquation (K := K) (homogeneousComponent d F)) := by
  let f : MvPolynomial (σ ⊕ Fin r) k →+* MvPolynomial σ K := parameterFibreRingHom
  have hSum : (∑ i ∈ Finset.range (d+1), homogeneousComponent i F) = F := by
    calc
      _ = ∑ i ∈ Finset.range (F.totalDegree+1), homogeneousComponent i F := by
        symm
        apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hF))
        intro i _ hi
        exact homogeneousComponent_eq_zero i F (by
          simpa only [mem_range, not_lt, Nat.succ_le_iff] using hi)
      _ = F := sum_homogeneousComponent F
  have he : f F = ∑ i ∈ Finset.range (d+1), f (homogeneousComponent i F) := by
    rw [← map_sum, hSum]
  change homogeneousComponent d (f F) = homogeneousComponent d (f (homogeneousComponent d F))
  rw [he, map_sum]
  apply Finset.sum_eq_single_of_mem d (by simp)
  intro i hi hne
  apply homogeneousComponent_eq_zero
  exact lt_of_le_of_lt (totalDegree_parameterFibreEquation_le_of_Homogeneous (K := K)
    (homogeneousComponent_isHomogeneous i F)) (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne)

/-- Uniform Cramer multiplication from the constant centre of the top
homogeneous parts of an affine chart's bounded equations. -/
theorem exists_uniform_affineProjectionMultiplicationLifts_at_cutoff
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) (N : ℕ)
    (hN : ∀ g : ι → MvPolynomial σ k, (∀ i, (g i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤ (Ideal.span (Set.range g)).radical →
      ∀ p : MvPolynomial σ k, p.IsHomogeneous (N+1) → p ∈ Ideal.span (Set.range g)) :
    ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).totalDegree ≤ d i) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (homogeneousComponent (d i) (F i))))).radical →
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
  let T (i : ι) := homogeneousComponent (d i) (F i)
  have hc (i : ι) : (homogeneousProjectionCenterCut (T i)).IsHomogeneous (d i) :=
    homogeneousProjectionCenterCut_isHomogeneous (homogeneousComponent_isHomogeneous _ _)
  have hTop := homogeneousProjection_genericLayer_of_center (K := K) T d (N+1)
    (fun i => homogeneousComponent_isHomogeneous _ _) (hN _ hc hCenter)
  have htEq (i : ι) : homogeneousComponent (d i) (parameterFibreEquation (K := K) (T i)) =
      homogeneousComponent (d i) (parameterFibreEquation (K := K) (F i)) :=
    (homogeneousComponent_parameterFibreEquation_of_degree_le (K := K) (F i) (d i) (hF i)).symm
  simp only [htEq] at hTop
  obtain ⟨s,row,_,hCard,_,hSpan,hcert⟩ :=
    exists_criticalLayer_multiplication_lifts F d N
      (fun i ↦ (totalDegree_parameterFibreEquation_le (K := K) (F i)).trans (hF i)) hTop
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
      (degreeOf_le_totalDegree _ _).trans ((hF i).trans (hd i))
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

theorem exists_uniform_affineProjectionMultiplicationLifts
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    ∃ N : ℕ, ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).totalDegree ≤ d i) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (homogeneousComponent (d i) (F i))))).radical →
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
  exact ⟨N,exists_uniform_affineProjectionMultiplicationLifts_at_cutoff (k := k) (σ := σ) (K := K) (r := r) d D hd N hN⟩


#print axioms exists_uniform_affineProjectionMultiplicationLifts

end GonalityDensity
