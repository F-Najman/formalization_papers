import DensityMordellLangDeformedCriticalBounds

/-! # Unit normalization of the original sliced equations -/

namespace GonalityDensity

open MvPolynomial

variable {k K σ ι : Type*} [Field k] [Field K] {r : ℕ}

/-- Scalar multiplication commutes with passing from a cut to the generic fibre. -/
theorem parameterFibreEquation_smul [Algebra (MvPolynomial (Fin r) k) K]
    (a : k) (p : MvPolynomial (σ ⊕ Fin r) k) :
    parameterFibreEquation (K := K) (a • p) =
      (algebraMap (MvPolynomial (Fin r) k) K (C a)) • parameterFibreEquation (K := K) p := by
  simp only [parameterFibreEquation, smul_eq_C_mul, map_mul, sumAlgEquiv_C_inl, map_C]

/-- Normalizing each nonzero cut by one of its nonzero coefficients preserves its
support, all weighted degrees, its projective height and the original fibre ideal. -/
theorem exists_normalized_sliceCuts [NumberField k]
    (f : ι → MvPolynomial (σ ⊕ Fin r) k) (hf : ∀ i, f i ≠ 0) :
    let K := FractionRing (MvPolynomial (Fin r) k)
    ∃ g : ι → MvPolynomial (σ ⊕ Fin r) k,
      (∀ i, ∃ a : (σ ⊕ Fin r) →₀ ℕ, (g i).coeff a = 1) ∧
      (∀ i, (g i).support = (f i).support) ∧
      (∀ i (w : σ ⊕ Fin r → ℕ), (g i).weightedTotalDegree w = (f i).weightedTotalDegree w) ∧
      (∀ i, (g i).logHeight = (f i).logHeight) ∧
      (∀ i, (parameterFibreEquation (K := K) (g i)).totalDegree =
        (parameterFibreEquation (K := K) (f i)).totalDegree) ∧
      Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (g i))) =
        Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (f i))) := by
  classical
  intro K
  have hCoeff (i : ι) : ∃ a, (f i).coeff a ≠ 0 := by
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr (hf i)
    exact ⟨a, MvPolynomial.mem_support_iff.mp ha⟩
  choose a ha using hCoeff
  let c (i : ι) : k := ((f i).coeff (a i))⁻¹
  have hc (i : ι) : c i ≠ 0 := inv_ne_zero (ha i)
  let g (i : ι) := c i • f i
  have hs (i : ι) : (g i).support = (f i).support := support_smul_eq (hc i) _
  let b (i : ι) : K := algebraMap (MvPolynomial (Fin r) k) K (C (c i))
  have hb (i : ι) : b i ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin r) k) K)).mpr
      ((map_ne_zero_iff _ (C_injective (Fin r) k)).mpr (hc i))
  have hg (i : ι) : parameterFibreEquation (K := K) (g i) =
      b i • parameterFibreEquation (K := K) (f i) := parameterFibreEquation_smul _ _
  refine ⟨g, ?_, hs, ?_, fun i ↦ MvPolynomial.logHeight_smul _ (hc i), ?_, ?_⟩
  · intro i
    refine ⟨a i, ?_⟩
    rw [show (g i).coeff (a i) = c i * (f i).coeff (a i) by
      simp [g, smul_eq_C_mul], show c i = ((f i).coeff (a i))⁻¹ from rfl,
      inv_mul_cancel₀ (ha i)]
  · intro i w
    rw [weightedTotalDegree, weightedTotalDegree, hs]
  · intro i
    rw [hg, totalDegree, totalDegree, support_smul_eq (hb i)]
  · apply le_antisymm <;> apply Ideal.span_le.mpr
    · rintro _ ⟨i, rfl⟩
      dsimp only
      rw [hg, smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      dsimp only
      have hRecover : (b i)⁻¹ • parameterFibreEquation (K := K) (g i) =
          parameterFibreEquation (K := K) (f i) := by
        rw [hg, smul_smul, inv_mul_cancel₀ (hb i), one_smul]
      rw [← hRecover, smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

end GonalityDensity

#print axioms GonalityDensity.parameterFibreEquation_smul
#print axioms GonalityDensity.exists_normalized_sliceCuts
