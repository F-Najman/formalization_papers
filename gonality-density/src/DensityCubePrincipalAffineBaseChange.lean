import DensityCubePrincipalAffineGeometricIntegrality

/-! # The polynomial principal open after extension of the field -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti
open scoped TensorProduct

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {d : ℕ}

noncomputable def principalAffineLocalizationTensorEquiv (a : MvPolynomial (Fin d) k) :
    K ⊗[k] Localization.Away a ≃ₐ[K]
      Localization.Away (MvPolynomial.map (algebraMap k K) a) := by
  let Q := K ⊗[k] MvPolynomial (Fin d) k
  let e : Q ≃ₐ[K] MvPolynomial (Fin d) K := MvPolynomial.algebraTensorAlgEquiv k K
  let t : Q := (1 : K) ⊗ₜ[k] a
  have ht : e t = MvPolynomial.map (algebraMap k K) a := by
    change e ((1 : K) ⊗ₜ[k] a) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  have h : Submonoid.map e (Submonoid.powers t) =
      Submonoid.powers (MvPolynomial.map (algebraMap k K) a) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers ht
  exact (IsLocalization.Away.tensorProductEquivTMulRight k K a
    (Localization.Away a)).trans (IsLocalization.algEquivOfAlgEquiv _ _ e h)

/-- The principal open defined by the mapped polynomial is the actual
scheme-theoretic pullback of the ground-field principal open. -/
noncomputable def principalAffineBaseChangeIso (a : MvPolynomial (Fin d) k) :
    Spec (.of (Localization.Away (MvPolynomial.map (algebraMap k K) a))) ≅
      pullback (Spec.algebraMap k (Localization.Away a)) (Spec.algebraMap k K) :=
  (Scheme.Spec.mapIso (principalAffineLocalizationTensorEquiv (K := K) a).toRingEquiv.toCommRingCatIso.op)
    ≪≫ (pullbackSpecIso k K (Localization.Away a)).symm ≪≫
      pullbackSymmetry (Spec.algebraMap k K) (Spec.algebraMap k (Localization.Away a))

@[reassoc]
theorem principalAffineBaseChangeIso_hom_snd (a : MvPolynomial (Fin d) k) :
    (principalAffineBaseChangeIso (K := K) a).hom ≫ pullback.snd
      (Spec.algebraMap k (Localization.Away a)) (Spec.algebraMap k K) =
      Spec.algebraMap K (Localization.Away (MvPolynomial.map (algebraMap k K) a)) := by
  simp only [principalAffineBaseChangeIso,Iso.trans_hom,Category.assoc,
    pullbackSymmetry_hom_comp_snd]
  rw [show (pullbackSpecIso k K (Localization.Away a)).symm.hom =
    (pullbackSpecIso k K (Localization.Away a)).inv from rfl, pullbackSpecIso_inv_fst']
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext t
  exact (principalAffineLocalizationTensorEquiv (K := K) a).commutes t

#print axioms principalAffineBaseChangeIso_hom_snd

end GonalityDensity
