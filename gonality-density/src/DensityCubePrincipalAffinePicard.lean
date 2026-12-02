import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

/-! # The Picard group of a principal polynomial parameter over a factorial base -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [UniqueFactorizationMonoid R] {d : ℕ} (h : MvPolynomial (Fin d) k)

/-- The Picard group of the base change of a principal polynomial open to a factorial
`k`-algebra is trivial. In particular its base change to each residue field is trivial. -/
theorem subsingleton_lineBundleClass_principalAffine_baseChange (hh : h ≠ 0) :
    Subsingleton (LineBundleClass (pullback (Spec.algebraMap k R)
      (Spec.algebraMap k (Localization.Away h)))) := by
  let Q := R ⊗[k] MvPolynomial (Fin d) k
  let e : Q ≃ₐ[R] MvPolynomial (Fin d) R := MvPolynomial.algebraTensorAlgEquiv k R
  have hQDomain : IsDomain Q := e.toMulEquiv.isDomain
  have hQFac : UniqueFactorizationMonoid Q := e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let hQ : Q := (1 : R) ⊗ₜ[k] h
  have hQ0 : hQ ≠ 0 := by
    intro h0
    have he := congrArg e h0
    change e ((1 : R) ⊗ₜ[k] h) = e 0 at he
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, map_zero] at he
    exact hh ((map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k R).injective)).mp he)
  let N := R ⊗[k] Localization.Away h
  let eN : N ≃ₐ[R] Localization.Away hQ :=
    IsLocalization.Away.tensorProductEquivTMulRight k R h (Localization.Away h)
  have : IsDomain (Localization.Away hQ) := IsLocalization.Away.isDomain _ hQ0
  have hNDomain : IsDomain N := eN.toMulEquiv.isDomain
  have hNFac : UniqueFactorizationMonoid N := eN.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let eP : pullback (Spec.algebraMap k R) (Spec.algebraMap k (Localization.Away h)) ≅ Spec (.of N) :=
    pullbackSpecIso k R (Localization.Away h)
  exact (LineBundleClass.pullbackEquiv eP).symm.toEquiv.subsingleton

#print axioms subsingleton_lineBundleClass_principalAffine_baseChange

end
end GonalityDensity
