import DensityMordellLangUniformAffineProjectionLifts
import DensityMordellLangSelectedChartWholeFibre
import DensityMordellLangActualBoxBlockMatrix

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues

set_option maxHeartbeats 850000

/-- Uniform Macaulay lifts descend to the actual selected chart, even when
the containing cutting fibre has other components or nilpotents. -/
theorem exists_uniform_selectedChart_multiplication_lifts
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] {r : ℕ}
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) (S : ℕ) (hS : 1 ≤ S) :
    ∃ (N E : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).totalDegree ≤ d i) → (∀ i, (F i).support.card ≤ S) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut
          (homogeneousComponent (d i) (F i))))).radical →
      let R := MvPolynomial (Fin r) k
      let K := FractionRing R
      let B := criticalLowMonomials σ N
      ∃ (δ : R) (M : σ → Matrix B B R), δ ≠ 0 ∧
        (∀ t, δ.degreeOf t ≤ E ∧ ∀ v i j, (M v i j).degreeOf t ≤ E) ∧
        (∀ {U : Type*} [Finite U] (a : U → Fin r →₀ ℕ) (pick : U → Option (σ × B × B)),
          logHeightAff (fun u ↦ ((pick u).elim δ (fun b ↦ M b.1 b.2.1 b.2.2)).coeff (a u)) ≤
            C₀ + C₁ * logHeightAff (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val)) ∧
        ∀ {A L : Type*} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
          [Field L] [Algebra k L] [Algebra R L] [Algebra K L]
          [IsScalarTower k R L] [IsScalarTower R K L]
          (e : A →ₐ[R] L) (_ : Function.Injective e) (y : σ → A),
          (∀ i, MvPolynomial.aeval (Sum.elim y (fun j ↦ algebraMap R A (X j))) (F i) = 0) →
          let u (j : B) := MvPolynomial.aeval y (monomial j.val 1)
          ∀ v j, algebraMap R A δ * (y v * u j) =
            ∑ i : B, algebraMap R A (M v i j) * u i := by
  classical
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  obtain ⟨N,hN⟩ := exists_uniform_affineProjectionMultiplicationLifts (k := k) (K := K) (σ := σ) (r := r) d D hd
  let B := criticalLowMonomials σ N
  let nTop := (Fintype.card σ).multichoose (N+1)
  let m := nTop + B.card
  let C₀ := totalWeight k * (Real.log m.factorial + m * Real.log S)
  have hl : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by exact_mod_cast hS)
  refine ⟨N,nTop*D,C₀,m,by dsimp [C₀]; positivity,by positivity,?_⟩
  intro F hF hFS hCenter _ _ _
  obtain ⟨δ,M,_,hδ,hM,hD,hH⟩ := hN F hF hCenter S hS hFS
  refine ⟨δ,M,fun h ↦ hδ (by simp [h]),hD,hH,?_⟩
  intro A L _ _ _ _ _ _ _ _ _ _ e he y hVan u
  let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
  let f : MvPolynomial σ K →ₐ[K] L := MvPolynomial.aeval (e ∘ y)
  have hf : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (parameterFibreEquation_aeval_of_chart e y (F i)).trans (by rw [hVan i,map_zero])
  let g := Ideal.Quotient.liftₐ I f hf
  have hx (v : σ) : g (Ideal.Quotient.mk I (X v)) = e (y v) := by
    change f (X v) = _
    exact MvPolynomial.aeval_X _ _
  have hu (j : B) : g (Ideal.Quotient.mk I (monomial j.val 1)) = e (u j) := by
    change MvPolynomial.aeval (e ∘ y) (monomial j.val 1) = e (MvPolynomial.aeval y (monomial j.val 1))
    simp [MvPolynomial.aeval_monomial]
  apply lift_matrix_descends_of_faithful_selected_field (algebraMap R A) (algebraMap R K)
    e.toRingHom he (fun c ↦ (e.commutes c).trans (IsScalarTower.algebraMap_apply R K L c)) u y δ
  intro v j
  have hMv : algebraMap R K δ •
      (Ideal.Quotient.mk I (X v) * Ideal.Quotient.mk I (monomial j.val 1)) =
      ∑ i : B, algebraMap R K (M v i j) • Ideal.Quotient.mk I (monomial i.val 1) := hM v j
  have hh := congrArg g hMv
  change algebraMap R K δ • (e (y v) * e (u j)) =
    ∑ i : B, algebraMap R K (M v i j) • e (u i)
  simpa only [map_smul,map_mul,map_sum,hx,hu] using hh

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_selectedChart_multiplication_lifts
