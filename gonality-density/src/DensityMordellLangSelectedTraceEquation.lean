import DensityMordellLangSelectedSeparatorFactor
import DensityMordellLangSelectedArtinTraceTests
import DensityMordellLangPrimitiveSimpleRootProjection

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

/-- A bounded whole-fibre eliminant for the separating element gives a single
bounded multiplier for exact linear trace tests on the chosen residue. -/
theorem exists_bounded_multiplier_for_selected_trace_tests
    {k A B : Type*} [Field k] [NumberField k] {n : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A]
    (p : MaximalSpectrum A) (t : A)
    (P : MvPolynomial (Fin (n+1)) k) (hP : P ≠ 0)
    (hVan : Polynomial.aeval t
      (normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) P) = 0)
    (hdistinct : ∀ q : MaximalSpectrum A, q ≠ p →
      minpoly (FractionRing (MvPolynomial (Fin n) k)) (Ideal.Quotient.mk q.asIdeal t) ≠
        minpoly (FractionRing (MvPolynomial (Fin n) k)) (Ideal.Quotient.mk p.asIdeal t))
    (u : B → A) (hu : Submodule.span (FractionRing (MvPolynomial (Fin n) k))
      (Set.range u) = ⊤) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    ∃ F : MvPolynomial (Fin (n+1)) k,
      F ≠ 0 ∧ F ∣ P ∧
      (∀ w : Fin (n+1) → ℕ, F.weightedTotalDegree w ≤ P.weightedTotalDegree w) ∧
      F.logHeight ≤ P.logHeight +
        Module.finrank ℚ k * (2 * ∑ j, P.degreeOf j : ℕ) * Real.log 2 ∧
      ∀ x : A, Ideal.Quotient.mk p.asIdeal x = 0 ↔
        ∀ i, Algebra.trace K A (Polynomial.aeval t (normVariableMap (K := K) F) * x * u i) = 0 := by
  classical
  intro K
  let H := normVariableMap (K := K) P
  have hH : H ≠ 0 := normVariableMap_ne_zero P hP
  obtain ⟨C,hCH,hCp,hCq⟩ :=
    exists_complementary_separator_factor p t H hH hVan hdistinct
  have hC : C ≠ 0 := by
    intro h
    exact hCp (by simp [h])
  have hdiv : C ^ 1 ∣ H := by simpa only [pow_one] using hCH
  obtain ⟨F,Q,hF,_,hFmap,_,_,_,_⟩ :=
    exists_primitive_models_with_degree_height k K (n := n) C H hC hH 1 hdiv
  have hFP : F ∣ P := by
    let E := finSuccEquiv k n
    have hh : E F ∣ E P := hF.dvd_of_fraction_map_dvd_fraction_map (K := K)
      (hFmap.dvd.trans hCH)
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm hh
  have hF0 : F ≠ 0 := fun h ↦ hF.ne_zero (by simp [h])
  have hD1 : F ^ 1 ∣ P := by simpa only [pow_one] using hFP
  change Associated (normVariableMap (K := K) F) C at hFmap
  obtain ⟨v,hv⟩ := hFmap.symm
  have hmap (q : MaximalSpectrum A) :
      Ideal.Quotient.mk q.asIdeal (Polynomial.aeval t (normVariableMap (K := K) F)) =
        Ideal.Quotient.mk q.asIdeal (Polynomial.aeval t C) *
          Ideal.Quotient.mk q.asIdeal (Polynomial.aeval t (v : K[X])) := by
    rw [← hv, map_mul, map_mul]
  have hunit (q : MaximalSpectrum A) :
      IsUnit (Ideal.Quotient.mk q.asIdeal (Polynomial.aeval t (v : K[X]))) :=
    (v.isUnit.map (Polynomial.aeval t)).map (Ideal.Quotient.mk q.asIdeal)
  refine ⟨F,hF0,hFP,?_,?_,?_⟩
  · intro w
    simpa only [one_mul] using weighted_degree_factor_with_multiplicity w F P 1 hF0 hP hD1
  · simpa only [Nat.cast_one,one_mul] using
      factor_height_with_multiplicity_le_partial_degrees F P hF0 hP hD1
  · intro x
    apply eq_zero_at_artin_component_iff_trace_tests p _ _ _ u hu
    · rw [hmap]
      letI : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
      exact mul_ne_zero hCp (hunit p).ne_zero
    · intro q hq
      rw [hmap, hCq q hq, zero_mul]

end GonalityDensity

#print axioms GonalityDensity.exists_bounded_multiplier_for_selected_trace_tests
