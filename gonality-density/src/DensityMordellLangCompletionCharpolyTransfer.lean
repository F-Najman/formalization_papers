import DensityMordellLangFiniteFreeDeformation
import DensityMordellLangDVRFibreCharpoly
import DensityMordellLangSurjectiveBorderPencil

/-! # Specializing the whole characteristic polynomial through the completed model -/

namespace GonalityDensity

open scoped Polynomial TensorProduct
open Polynomial

/-- A surjective algebra homomorphism sends the characteristic polynomial of an element
to a divisor through the characteristic polynomial of its image. -/
theorem charpoly_lmul_dvd_of_surjective {K A B : Type*} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Module.Finite K A] [Module.Finite K B]
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (x : A) :
    (Algebra.lmul K B (f x)).charpoly ∣ (Algebra.lmul K A x).charpoly := by
  classical
  let b := Module.finBasis K A
  let T := Algebra.lmul K A x
  let U := Algebra.lmul K B (f x)
  rw [← T.charpoly_toMatrix b]
  apply charpoly_dvd_matrix_charpoly_of_spanning U (f ∘ b) (T.toMatrix b b)
  · rw [Set.range_comp]
    change Submodule.span K (f.toLinearMap '' Set.range b) = ⊤
    rw [← Submodule.map_span f.toLinearMap, b.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hf
  · intro j
    simp only [Function.comp_apply, LinearMap.toMatrix_apply]
    have h := congrArg f (b.sum_repr (T (b j)))
    change (f x * f (b j)) = _
    have ht : f (T (b j)) = f x * f (b j) := map_mul f x (b j)
    simpa only [map_sum, map_smul, ht] using h.symm

section Completion

variable (k : Type*) [Field k]
local notation "ParamIdeal" => Ideal.span {(X : k[X])}
local notation "Rhat" => AdicCompletion (Ideal.span {(Polynomial.X : Polynomial k)}) (Polynomial k)
local notation "parameter" => AdicCompletion.of (Ideal.span {(Polynomial.X : Polynomial k)}) (Polynomial k) Polynomial.X
variable {B S : Type*} [CommRing B] [Field S]
  [Algebra k[X] B] [Algebra k B] [IsScalarTower k k[X] B]
  [Algebra k[X] S] [Algebra (AdicCompletion (Ideal.span {(Polynomial.X : Polynomial k)}) k[X]) S]
  [IsScalarTower k[X] (AdicCompletion (Ideal.span {(Polynomial.X : Polynomial k)}) k[X]) S]
local notation "Special" => B ⧸ deformationFibreIdeal k B
local notation "Generic" => S ⊗[k[X]] B

set_option maxHeartbeats 1000000 in
/-- For an affine cut algebra whose special fibre is finite and whose parameter is a
nonzerodivisor, the whole special-fibre characteristic polynomial survives after removal
of the common deformation parameter from a generic eliminant. -/
theorem whole_charpoly_dvd_first_deformation_coefficient
    [Module.Finite k Special] [Module.Finite S Generic]
    (hreg : Function.Injective fun z : B ↦ (X : k[X]) • z)
    (hinj : Function.Injective (algebraMap Rhat S))
    (D : Polynomial (Polynomial k)) (hD : D ≠ 0) (x : B)
    (hdiv : (Algebra.lmul S Generic ((1 : S) ⊗ₜ[k[X]] x)).charpoly ∣
      (deformationParameterMap parameter D).map (algebraMap Rhat S)) :
    D.trailingCoeff ≠ 0 ∧
      (Algebra.lmul k Special (Ideal.Quotient.mk _ x)).charpoly ∣ D.trailingCoeff := by
  obtain ⟨b, lift, e, hb, he⟩ := deformationCompletion_of_finite_specialFibre k hreg
  let A := AdicCompletion (deformationFibreIdeal k B) B
  let x' := deformationCompletionOf ParamIdeal x
  let : Module.Free Rhat A := Module.Free.of_basis b
  let : Module.Finite Rhat A := Module.Finite.of_basis b
  let f := deformationBaseChangeMap (S := S) (B := B) ParamIdeal
  have hf : Function.Surjective f := deformationBaseChangeMap_surjective ParamIdeal b lift hb
  have hdiv' := (charpoly_lmul_dvd_of_surjective f hf ((1 : S) ⊗ₜ[k[X]] x)).trans hdiv
  rw [deformationBaseChangeMap_one_tmul, fibre_charpoly_baseChange] at hdiv'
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
      Algebra.lmul k Special (Ideal.Quotient.mk _ x) := by
    ext z
    simp only [LinearEquiv.conj_apply_apply, AlgEquiv.toLinearEquiv_apply]
    change e (((1 : k) ⊗ₜ[Rhat] x') * e.symm z) = Ideal.Quotient.mk _ x * z
    rw [map_mul, e.apply_symm_apply, he x]
  rw [← e.toLinearEquiv.charpoly_conj, hcomm] at hs
  exact ⟨hn, hs⟩

/-- The selected residue polynomial occurs in the specialized eliminant with its
full local intersection length. -/
theorem local_charpoly_pow_dvd_first_deformation_coefficient
    [Module.Finite k Special] [Module.Finite S Generic]
    (hreg : Function.Injective fun z : B ↦ (X : k[X]) • z)
    (hinj : Function.Injective (algebraMap Rhat S))
    (D : Polynomial (Polynomial k)) (hD : D ≠ 0) (x : B)
    (hdiv : (Algebra.lmul S Generic ((1 : S) ⊗ₜ[k[X]] x)).charpoly ∣
      (deformationParameterMap parameter D).map (algebraMap Rhat S))
    (q : Ideal Special) [q.IsMaximal] :
    D.trailingCoeff ≠ 0 ∧
      (Algebra.lsmul k k (Special ⧸ q) (Ideal.Quotient.mk _ x : Special)).charpoly ^
        (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat ∣ D.trailingCoeff := by
  obtain ⟨hn, hχ⟩ := whole_charpoly_dvd_first_deformation_coefficient k hreg hinj D hD x hdiv
  exact ⟨hn, (residue_charpoly_pow_localLength_dvd k Special q (Ideal.Quotient.mk _ x)).trans hχ⟩

end Completion

end GonalityDensity

#print axioms GonalityDensity.whole_charpoly_dvd_first_deformation_coefficient
#print axioms GonalityDensity.local_charpoly_pow_dvd_first_deformation_coefficient
