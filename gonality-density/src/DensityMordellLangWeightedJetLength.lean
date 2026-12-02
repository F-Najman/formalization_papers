import DensityMordellLangWeightedJetQuotient
import Mathlib.RingTheory.LocalRing.Length

/-! # Local length bounds from weighted jets -/

open scoped ENNReal

namespace GonalityDensity

variable {σ K : Type*} [Field K]

private noncomputable def powerSeries_residueFieldAlgEquiv :
    IsLocalRing.ResidueField (MvPowerSeries σ K) ≃ₐ[K] K := by
  let S := MvPowerSeries σ K
  let cc : S →+* K := MvPowerSeries.constantCoeff
  have hsurj : Function.Surjective cc := fun a ↦ ⟨MvPowerSeries.C a, MvPowerSeries.constantCoeff_C a⟩
  have hker : IsLocalRing.maximalIdeal S = RingHom.ker cc := by
    ext f
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker,
      MvPowerSeries.isUnit_iff_constantCoeff]
    simp [cc, isUnit_iff_ne_zero]
  let e := (Ideal.quotEquivOfEq hker).trans (cc.quotientKerEquivOfSurjective hsurj)
  refine { e with commutes' := fun a ↦ ?_ }
  change e (Ideal.Quotient.mk _ (algebraMap K S a)) = _
  change cc.quotientKerEquivOfSurjective hsurj
    (Ideal.quotEquivOfEq hker (Ideal.Quotient.mk _ (algebraMap K S a))) = _
  rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self_apply]

/-- Over the formal local ring, the quotient length equals the number of
retained monomials, because the residue degree over the coefficient field is one. -/
theorem length_weightedJetQuotient (w : σ → ℝ≥0∞) (t : ℝ≥0∞)
    [Fintype (LowWeightExponent w t)] :
    Module.length (MvPowerSeries σ K)
      (MvPowerSeries σ K ⧸ weightedJetIdeal (K := K) w t) =
        Fintype.card (LowWeightExponent w t) := by
  let S := MvPowerSeries σ K
  let I := weightedJetIdeal (K := K) w t
  let M := S ⧸ I
  let e : IsLocalRing.ResidueField S ≃ₐ[K] K := powerSeries_residueFieldAlgEquiv
  have hres : Module.length (IsLocalRing.ResidueField K) (IsLocalRing.ResidueField S) = 1 := by
    rw [← Module.length_eq_of_surjective (M := IsLocalRing.ResidueField S)
      (R := IsLocalRing.ResidueField K) IsLocalRing.residue_surjective, e.toLinearEquiv.length_eq]
    simp
  have : Module.Finite K M :=
    Module.Finite.of_surjective (weightedJetQuotientLinearEquiv (K := K) w t).symm.toLinearMap
      (weightedJetQuotientLinearEquiv (K := K) w t).symm.surjective
  have h := IsLocalRing.length_restrictScalars K S M
  rw [hres, mul_one, Module.length_eq_finrank] at h
  have hfin : Module.finrank K M = Fintype.card (LowWeightExponent w t) :=
    finrank_weightedJetQuotient (K := K) w t
  exact h.symm.trans (congrArg ((↑) : ℕ → ℕ∞) hfin)

/-- If an ideal has weighted order at least t, the length of the quotient by its
n-th power is bounded below by the number of monomials of weight below n t. -/
theorem card_lowWeightExponent_le_length_pow_quotient
    {I : Ideal (MvPowerSeries σ K)} (w : σ → ℝ≥0∞) {t : ℝ≥0∞}
    (hI : I ≤ weightedJetIdeal w t) (n : ℕ) [Fintype (LowWeightExponent w (n • t))] :
    (Fintype.card (LowWeightExponent w (n • t)) : ℕ∞) ≤
      Module.length (MvPowerSeries σ K) (MvPowerSeries σ K ⧸ I ^ n) := by
  rw [← length_weightedJetQuotient (K := K) w (n • t)]
  let h := pow_le_weightedJetIdeal w hI n
  exact Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

end GonalityDensity

#print axioms GonalityDensity.length_weightedJetQuotient
#print axioms GonalityDensity.card_lowWeightExponent_le_length_pow_quotient
