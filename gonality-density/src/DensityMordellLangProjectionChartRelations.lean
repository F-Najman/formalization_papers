import DensityMordellLangProjectiveWordCompatibility
import DensityMordellLangProjectivePrimeTransition
import DensityMordellLangOriginalChartAffineCoordinates

/-! # Transport of homogeneous relations to the actual normalization charts -/

namespace GonalityDensity

open AlgebraicGeometry MvPolynomial Finset HomogeneousLocalization
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra
universe u

/-- On a domain the degree-zero chart map kills no nonzero homogeneous element:
clearing the denominator fⁿ recovers its numerator. -/
theorem coneToProjectiveChart_homogeneous_zero_iff {k A : Type*} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] (H : ℕ → Submodule k A) [GradedAlgebra H]
    {f : A} (hf : f ∈ H 1) (hf₀ : f ≠ 0) {n : ℕ} (a : A) (ha : a ∈ H n) :
    coneToProjectiveChart H hf a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [coneToProjectiveChart_apply_homogeneous H hf a ha] at h
    have hh := congrArg HomogeneousLocalization.val h
    rw [Away.val_mk,val_zero,Localization.mk_eq_mk',IsLocalization.mk'_eq_zero_iff] at hh
    obtain ⟨b,hb⟩ := hh
    obtain ⟨c,hc⟩ := b.property
    exact (mul_eq_zero.mp hb).resolve_left (hc ▸ pow_ne_zero c hf₀)
  · rintro rfl; exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- The actual original-coordinate functions on any selected normalization
chart detect the homogeneous prime of its cone, in all degrees. -/
theorem projectionChart_original_aeval_zero_iff {k σ : Type u} [Field k] [CharZero k] [Fintype σ]
    (p : ProjectiveSpectrum (homogeneousSubmodule σ k)) {n : ℕ}
    (M : Fin (n+1) → σ → k) (i : Fin (n+1)) :
    let I := p.asHomogeneousIdeal
    let g := gradedPolynomialProjection I M
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    let A := projectionSourceChart g i 1
    let : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    g (normalizedProjectionDenominator i 1) ≠ 0 →
    ∀ (P : MvPolynomial σ k) {d : ℕ}, P.IsHomogeneous d →
      (aeval (fun t ↦ projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X t))) P = 0 ↔
        P ∈ I.toIdeal) := by
  intro I g ρ A hAk hf P d hP
  let ψ := (projectionChartReadCone g i 1).comp (Ideal.Quotient.mk I.toIdeal)
  have he : ψ = (aeval (fun t ↦ projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X t))) : _ →ₐ[k] A).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,aeval_C]
      change projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (C a)) = ρ (C a)
      rw [projectionChartCoordinateHom_C_eq_readCone]
      congr 1
      change Ideal.Quotient.mk I.toIdeal (C a) = Ideal.Quotient.mk I.toIdeal (projectionPullback M (C a))
      rw [show projectionPullback M (C a) = C a from aeval_C (R:=k) _ _]
    · intro t
      change _ = (aeval (fun t ↦ projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X t))) (X t))
      rw [aeval_X]
      rfl
  change _ = 0 ↔ _
  rw [← show ψ P = aeval (fun t ↦ projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X t))) P from RingHom.congr_fun he P]
  exact (coneToProjectiveChart_homogeneous_zero_iff I.quotientGrading _ hf _
      (Submodule.mem_map.mpr ⟨P,hP,rfl⟩)).trans Ideal.Quotient.eq_zero_iff_mem

/-- If two choices of factor chart detect the same linear relations on
each homogeneous block then their product chart evaluations detect the
same relations. The factor rings and fields can be different. -/
theorem finChartTensor_relation_iff_of_factor_relations {k : Type u} [Field k]
    {J : Type*} [Fintype J] {n : ℕ} (A B : Fin n → CommAlgCat.{u} k)
    (v : ∀ i, J → A i) (w : ∀ i, J → B i)
    (h : ∀ i (c : J → k), (∑ t, c t • v i t) = 0 ↔ (∑ t, c t • w i t) = 0)
    (c : J → k) :
    (∑ t, c t • ∏ i, finFieldTensorInclude k n A i (v i t)) = 0 ↔
      (∑ t, c t • ∏ i, finFieldTensorInclude k n B i (w i t)) = 0 := by
  rw [finChartTensor_relation_iff_piTensor,finChartTensor_relation_iff_piTensor]
  choose f hf using fun i ↦ exists_linearMap_on_columns_of_relation_implication (v i) (w i) (fun a ↦ (h i a).mp)
  choose g hg using fun i ↦ exists_linearMap_on_columns_of_relation_implication (w i) (v i) (fun a ↦ (h i a).mpr)
  constructor
  · intro hh
    simpa only [map_sum,map_smul,PiTensorProduct.map_tprod,hf,map_zero] using congrArg (PiTensorProduct.map f) hh
  · intro hh
    simpa only [map_sum,map_smul,PiTensorProduct.map_tprod,hg,map_zero] using congrArg (PiTensorProduct.map g) hh

end GonalityDensity

#print axioms GonalityDensity.projectionChart_original_aeval_zero_iff
#print axioms GonalityDensity.finChartTensor_relation_iff_of_factor_relations
