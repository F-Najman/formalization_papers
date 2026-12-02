import DensityMordellLangUniformNormBounds

/-! # The same norm polynomial controls index, partial degrees and coefficient height -/

namespace GonalityDensity

open MvPolynomial Height
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- A fixed finite coordinate family on an integral projection determines one
norm form. Evaluating it gives the actual function-field norm and preserves the
index seen on any compatible formal branch. -/
theorem exists_coordinateFieldNormForm_with_weightedIndex
    {k F σ K L A ι : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    [CommRing A] [IsDomain A] [Algebra k A] [Fintype ι]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Field K] [Algebra k K] [Algebra (MvPolynomial σ k) K]
    [IsFractionRing (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K]
    [Field L] [Algebra (MvPolynomial σ k) L] [Algebra A L] [Algebra K L]
    [IsScalarTower (MvPolynomial σ k) A L] [IsScalarTower (MvPolynomial σ k) K L]
    [FiniteDimensional K L] (b : ι → A) (hb : ∀ i, IsIntegral (MvPolynomial σ k) (b i)) :
    ∃ Q : MvPolynomial ι (MvPolynomial σ k), Q.IsHomogeneous (Module.finrank K L) ∧
    ∀ (P : ι → MvPolynomial σ k),
      let v : A := ∑ i, algebraMap (MvPolynomial σ k) A (P i) * b i
      let N := MvPolynomial.eval P Q
      algebraMap (MvPolynomial σ k) K N = Algebra.norm K (algebraMap A L v) ∧
      (∀ (x : σ → F) (φ : A →ₐ[k] MvPowerSeries σ F)
        (_ : ∀ i, φ (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i)) =
          MvPowerSeries.C (x i) + MvPowerSeries.X i)
        (r : σ → ℕ) (t : ℝ≥0∞),
        φ v ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t →
        t ≤ MvPolynomial.weightedIndex r x (MvPolynomial.map (algebraMap k F) N)) := by
  let R := MvPolynomial σ k
  let z (i : ι) : L := algebraMap A L (b i)
  have hz (i : ι) : IsIntegral R (z i) := (hb i).map (IsScalarTower.toAlgHom R A L)
  obtain ⟨Q, hQ, hNorm⟩ := exists_integral_normForm (k := k) (K := K) z hz
  refine ⟨Q, hQ, fun P ↦ ?_⟩
  let v : A := ∑ i, algebraMap R A (P i) * b i
  have hMap : algebraMap A L v = ∑ i, (algebraMap R K (P i)) • z i := by
    rw [show v = _ from rfl, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R A L,
      ← IsScalarTower.algebraMap_apply R K L]
  have hn : algebraMap R K (MvPolynomial.eval P Q) = Algebra.norm K (algebraMap A L v) := by
    rw [hMap]
    exact hNorm P
  refine ⟨hn, ?_⟩
  have hv : IsIntegral R v :=
    IsIntegral.sum _ fun i _ ↦ isIntegral_algebraMap.mul (hb i)
  obtain ⟨N, hN, hWeighted⟩ := exists_weighted_fieldNormRepresentative
    (K := K) (L := L) (F := F) v hv
  have hEq : N = MvPolynomial.eval P Q := IsFractionRing.injective R K (hN.trans hn.symm)
  simpa only [hEq] using hWeighted

end GonalityDensity

#print axioms GonalityDensity.exists_coordinateFieldNormForm_with_weightedIndex
