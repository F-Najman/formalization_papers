import DensityMordellLangPureComponentsDominateProjection

namespace GonalityDensity

open MvPolynomial

/-- Each normalization coordinate avoids every full-dimensional prime of the
original cone. -/
theorem graphLinearForm_notMem_fullDimension
    {k σ : Type*} [Field k] [Fintype σ] {r : ℕ}
    (I p : Ideal (MvPolynomial σ k)) (hp : I ≤ p) (M : Fin r → σ → k)
    (hfin : ((Ideal.Quotient.mkₐ k I).comp (projectionPullback M)).toRingHom.Finite)
    (hd : ringKrullDim (MvPolynomial σ k ⧸ p) = r) (j : Fin r) :
    projectionLinearForm M j ∉ p := by
  let R := MvPolynomial (Fin r) k
  let g := ((Ideal.Quotient.mkₐ k I).comp (projectionPullback M)).toRingHom
  let f := (Ideal.Quotient.factor hp).comp g
  have hf : f.Finite := (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hp)).comp hfin
  have hR : ringKrullDim R = r := by
    dsimp [R]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  letI : FiniteRingKrullDim R := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hR
  have hinj := RingHom.injective_of_isIntegral_of_ringKrullDim_le f hf.to_isIntegral (by rw [hR,hd])
  intro h
  have hh : f (X j) = 0 := by
    change Ideal.Quotient.mk p (projectionPullback M (X j)) = 0
    rw [show projectionPullback M (X j) = projectionLinearForm M j from MvPolynomial.aeval_X (R := k) _ _]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact X_ne_zero j (hinj (hh.trans (map_zero f).symm))

end GonalityDensity

#print axioms GonalityDensity.graphLinearForm_notMem_fullDimension
