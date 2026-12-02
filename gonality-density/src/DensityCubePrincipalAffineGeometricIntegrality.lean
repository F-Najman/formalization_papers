import DensityCubePrincipalAffinePicard
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # The principal affine parameter projection is geometrically integral -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- A nonempty principal open of polynomial affine space remains integral
over every extension of the base field. -/
theorem geometricallyIntegral_principalAffineStructure
    {k : Type u} [Field k] {d : ℕ} (a : MvPolynomial (Fin d) k) (ha : a ≠ 0) :
    GeometricallyIntegral (Spec.algebraMap k (Localization.Away a)) := by
  constructor
  rw [geometrically_iff_of_commRing]
  intro K _ _ Z fst snd h
  let Q := K ⊗[k] MvPolynomial (Fin d) k
  let e : Q ≃ₐ[K] MvPolynomial (Fin d) K := MvPolynomial.algebraTensorAlgEquiv k K
  have : IsDomain Q := e.toMulEquiv.isDomain
  let aQ : Q := (1 : K) ⊗ₜ[k] a
  have haQ : aQ ≠ 0 := by
    intro hz
    have he := congrArg e hz
    change e ((1 : K) ⊗ₜ[k] a) = e 0 at he
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, map_zero] at he
    exact ha ((map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k K).injective)).mp he)
  let N := K ⊗[k] Localization.Away a
  let eN : N ≃ₐ[K] Localization.Away aQ :=
    IsLocalization.Away.tensorProductEquivTMulRight k K a (Localization.Away a)
  have : IsDomain (Localization.Away aQ) := IsLocalization.Away.isDomain _ haQ
  have : IsDomain N := eN.toMulEquiv.isDomain
  let eP := h.isoPullback ≪≫ pullbackSymmetry (Spec.algebraMap k (Localization.Away a)) (Spec.algebraMap k K) ≪≫
    pullbackSpecIso k K (Localization.Away a)
  letI : Nonempty Z := ⟨eP.inv (⊥ : PrimeSpectrum N)⟩
  exact isIntegral_of_isOpenImmersion eP.hom

#print axioms geometricallyIntegral_principalAffineStructure

end GonalityDensity
