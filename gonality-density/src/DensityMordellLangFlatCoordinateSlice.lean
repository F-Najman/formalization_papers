import DensityMordellLangWeightedDerivativeIdeal
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # A coordinate slice at an algebraically independent set of constants is flat -/

open MvPolynomial TensorProduct
open scoped TensorProduct

namespace GonalityDensity

private theorem flat_injective_to_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    (f : R →+* F) (hf : Function.Injective f) : f.Flat := by
  let K := FractionRing R
  let g : K →+* F := IsFractionRing.lift hf
  have hg : g.Flat := RingHom.Flat.of_isField (Field.toIsField K) g
  have hloc : (algebraMap R K).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (nonZeroDivisors R))
  have he : g.comp (algebraMap R K) = f :=
    RingHom.ext fun x ↦ IsFractionRing.lift_algebraMap hf x
  exact he ▸ hloc.comp hg

private theorem flat_mvPolynomial_map {R S τ : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) : (MvPolynomial.map (σ := τ) f).Flat := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf
  let e := (Algebra.TensorProduct.comm R (MvPolynomial τ R) S).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := τ) R S).toRingEquiv
  have h : (algebraMap (MvPolynomial τ R) (MvPolynomial τ R ⊗[R] S)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have he : e.toRingHom.comp (algebraMap (MvPolynomial τ R) (MvPolynomial τ R ⊗[R] S)) =
      MvPolynomial.map f := by
    apply RingHom.ext
    intro p
    change e (p ⊗ₜ[R] 1) = _
    simp [e, RingHom.algebraMap_toAlgebra]
  exact he ▸ h.comp (RingHom.Flat.of_bijective e.bijective)

private theorem flat_coeToMvPowerSeries {F τ : Type*} [Field F] [Finite τ] :
    (MvPolynomial.coeToMvPowerSeries.ringHom (σ := τ) (R := F)).Flat := by
  let P := MvPolynomial τ F
  let I := MvPolynomial.idealOfVars τ F
  let e := MvPowerSeries.toAdicCompletionAlgEquiv τ F
  have h : (algebraMap P (AdicCompletion I P)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have he : e.symm.toRingHom.comp (algebraMap P (AdicCompletion I P)) =
      MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply RingHom.ext
    intro p
    change e.symm (algebraMap P (AdicCompletion I P) p) = (p : MvPowerSeries τ F)
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (MvPowerSeries.toAdicCompletion_coe p).symm
  exact he ▸ h.comp (RingHom.Flat.of_bijective e.symm.bijective)

private theorem flat_taylor {F τ : Type*} [Field F] (a : τ → F) :
    (MvPolynomial.taylor a).toRingHom.Flat := by
  apply RingHom.Flat.of_bijective
  refine ⟨?_, ?_⟩
  · refine Function.LeftInverse.injective (g := MvPolynomial.taylor (-a)) ?_
    intro P
    simp [MvPolynomial.taylor_taylor]
  · intro P
    exact ⟨MvPolynomial.taylor (-a) P, by simp [MvPolynomial.taylor_taylor]⟩

/-- The transverse partial Taylor map is flat whenever the coordinates held
fixed are algebraically independent over the ground field. -/
theorem flat_partialFormalTaylor_sum {k F τ η : Type*} [Field k] [Field F] [Algebra k F] [Finite τ]
    (a : τ ⊕ η → F) (ha : AlgebraicIndependent k (a ∘ (Sum.inr : η → τ ⊕ η))) :
    (partialFormalTaylor (k := k) a (j := Sum.inl) Sum.inl_injective).Flat := by
  let f : MvPolynomial η k →+* F := (MvPolynomial.aeval (a ∘ Sum.inr)).toRingHom
  let e := MvPolynomial.sumAlgEquiv k τ η
  let g : MvPolynomial (τ ⊕ η) k →+* MvPowerSeries τ F :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp
      ((MvPolynomial.taylor (a ∘ Sum.inl)).toRingHom.comp
        ((MvPolynomial.map f).comp e.toRingHom))
  have hId : partialFormalTaylor a (j := Sum.inl) Sum.inl_injective = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [partialFormalTaylor, g, e, f, MvPolynomial.sumAlgEquiv_C_inl]
    · intro i
      cases i with
      | inl x =>
        simp [partialFormalTaylor, g, e, f, MvPolynomial.sumAlgEquiv_X_inl,
          MvPolynomial.taylor_X, MvPolynomial.killCompl]
      | inr y =>
        simp [partialFormalTaylor, g, e, f, MvPolynomial.sumAlgEquiv_X_inr,
          MvPolynomial.taylor_X, MvPolynomial.killCompl]
  rw [hId]
  exact (((RingHom.Flat.of_bijective e.bijective).comp
    (flat_mvPolynomial_map f (flat_injective_to_field f ha))).comp
      (flat_taylor _)).comp flat_coeToMvPowerSeries

end GonalityDensity

#print axioms GonalityDensity.flat_partialFormalTaylor_sum
