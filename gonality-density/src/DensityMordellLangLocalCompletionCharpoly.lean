import DensityMordellLangCompletionCharpolyTransfer

/-! # Specializing to an isolated local quotient -/

namespace GonalityDensity

open scoped Polynomial TensorProduct
open Polynomial

section Completion

variable (k : Type*) [Field k]
local notation "ParamIdeal" => Ideal.span {(X : k[X])}
local notation "Rhat" => AdicCompletion (Ideal.span {(Polynomial.X : Polynomial k)}) (Polynomial k)
local notation "parameter" => AdicCompletion.of (Ideal.span {(Polynomial.X : Polynomial k)}) (Polynomial k) Polynomial.X
variable {B L S : Type*} [CommRing B] [CommRing L] [Field S]
  [Algebra k[X] B] [Algebra k[X] L] [Algebra k L] [IsScalarTower k k[X] L]
  [Algebra k[X] S] [Algebra (AdicCompletion (Ideal.span {(Polynomial.X : Polynomial k)}) k[X]) S]
  [IsScalarTower k[X] (AdicCompletion (Ideal.span {(Polynomial.X : Polynomial k)}) k[X]) S]
local notation "Special" => L ⧸ deformationFibreIdeal k L
local notation "Generic" => S ⊗[k[X]] B

set_option maxHeartbeats 1000000 in
/-- If global polynomials generate a finite local special fibre with regular deformation
parameter, its whole characteristic polynomial divides the initial coefficient of the
global generic eliminant. Only the local special fibre is assumed finite. -/
theorem whole_local_charpoly_dvd_first_deformation_coefficient
    [Module.Finite k Special] [Module.Finite S Generic]
    (φ : B →ₐ[k[X]] L)
    (hφ : Function.Surjective (Ideal.Quotient.mk (deformationFibreIdeal k L) ∘ φ))
    (hreg : Function.Injective fun z : L ↦ (X : k[X]) • z)
    (hinj : Function.Injective (algebraMap Rhat S))
    (D : Polynomial (Polynomial k)) (hD : D ≠ 0) (x : B)
    (hdiv : (Algebra.lmul S Generic ((1 : S) ⊗ₜ[k[X]] x)).charpoly ∣
      (deformationParameterMap parameter D).map (algebraMap Rhat S)) :
    D.trailingCoeff ≠ 0 ∧
      (Algebra.lmul k Special (Ideal.Quotient.mk _ (φ x))).charpoly ∣ D.trailingCoeff := by
  let b₀ := Module.finBasis k Special
  choose lift hlift using fun i ↦ hφ (b₀ i)
  obtain ⟨b, hb⟩ := deformationCompletion_basis b₀ (φ ∘ lift) hlift hreg
  obtain ⟨e, he⟩ := deformationCompletion_specialFibre k b₀ b
  let A := AdicCompletion (deformationFibreIdeal k L) L
  let x' := deformationCompletionOf ParamIdeal (φ x)
  let : Module.Free Rhat A := Module.Free.of_basis b
  let : Module.Finite Rhat A := Module.Finite.of_basis b
  let f := (deformationBaseChangeMap (S := S) (B := L) ParamIdeal).comp
    (Algebra.TensorProduct.map (AlgHom.id S S) φ)
  have f_tmul (y : B) : f ((1 : S) ⊗ₜ[k[X]] y) =
      (1 : S) ⊗ₜ[Rhat] deformationCompletionOf ParamIdeal (φ y) := by
    simp [f]
  have hf : Function.Surjective f := by
    apply (LinearMap.range_eq_top (f := f.toLinearMap)).mp
    rw [eq_top_iff, ← (b.baseChange S).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨(1 : S) ⊗ₜ[k[X]] lift i, ?_⟩
    simp only [AlgHom.toLinearMap_apply, f_tmul, Module.Basis.baseChange_apply, hb, Function.comp_apply]
  have hdiv' := (charpoly_lmul_dvd_of_surjective f hf ((1 : S) ⊗ₜ[k[X]] x)).trans hdiv
  rw [f_tmul, fibre_charpoly_baseChange] at hdiv'
  have ht0 : deformationParameterReduction k parameter = 0 := by
    rw [deformationParameterReduction_of, eval_X]
  have ht : algebraMap Rhat S parameter ≠ 0 := (map_ne_zero_iff _ hinj).mpr (deformationParameter_ne_zero k)
  obtain ⟨hn, hs⟩ := first_deformation_coefficient_dvd_of_monic
    (deformationParameterReduction k) parameter ht0 hinj ht D hD
    (Algebra.lmul Rhat A x').charpoly (LinearMap.charpoly_monic _) hdiv'
  change (Algebra.lmul Rhat A x').charpoly.map (algebraMap Rhat k) ∣
    D.trailingCoeff.map (algebraMap k k) at hs
  rw [Algebra.algebraMap_self, Polynomial.map_id] at hs
  rw [← fibre_charpoly_baseChange] at hs
  have hcomm : e.toLinearEquiv.conj (Algebra.lmul k (k ⊗[Rhat] A) ((1 : k) ⊗ₜ[Rhat] x')) =
      Algebra.lmul k Special (Ideal.Quotient.mk _ (φ x)) := by
    ext z
    simp only [LinearEquiv.conj_apply_apply, AlgEquiv.toLinearEquiv_apply]
    change e (((1 : k) ⊗ₜ[Rhat] x') * e.symm z) = Ideal.Quotient.mk _ (φ x) * z
    rw [map_mul, e.apply_symm_apply, he (φ x)]
  rw [← e.toLinearEquiv.charpoly_conj, hcomm] at hs
  exact ⟨hn, hs⟩

end Completion

end GonalityDensity

#print axioms GonalityDensity.whole_local_charpoly_dvd_first_deformation_coefficient
