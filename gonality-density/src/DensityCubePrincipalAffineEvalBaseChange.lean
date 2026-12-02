import DensityCubePrincipalAffineBaseChange
import DensityCubeProductBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Evaluation over the ground field in the geometric parameter space -/

open AlgebraicGeometry CategoryTheory Limits
open MvPolynomial TauCeti
open scoped TensorProduct

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {d : ℕ}

noncomputable def principalAffineEval (a : MvPolynomial (Fin d) k) (x : Fin d → k)
    (hx : eval x a ≠ 0) : Localization.Away a →+* k :=
  IsLocalization.Away.lift (S := Localization.Away a) a (g := eval x)
    (isUnit_iff_ne_zero.mpr hx)

theorem principalAffineEval_comp (a : MvPolynomial (Fin d) k) (x : Fin d → k)
    (hx : eval x a ≠ 0) :
    (principalAffineEval a x hx).comp (algebraMap (MvPolynomial (Fin d) k) (Localization.Away a)) =
      eval x := IsLocalization.Away.lift_comp a _

theorem principalAffineEval_over (a : MvPolynomial (Fin d) k) (x : Fin d → k)
    (hx : eval x a ≠ 0) :
    Spec.map (CommRingCat.ofHom (principalAffineEval a x hx)) ≫
      Spec.algebraMap k (Localization.Away a) = 𝟙 _ := by
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change principalAffineEval a x hx (algebraMap k (Localization.Away a) t) = t
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (Localization.Away a)]
  exact (DFunLike.congr_fun (principalAffineEval_comp a x hx) (C t)).trans (eval_C _)

theorem principalAffineLocalizationTensorEquiv_apply_poly
    (a T : MvPolynomial (Fin d) k) :
    principalAffineLocalizationTensorEquiv (K := K) a
      ((1 : K) ⊗ₜ[k] algebraMap _ (Localization.Away a) T) =
      algebraMap _ (Localization.Away (MvPolynomial.map (algebraMap k K) a))
        (MvPolynomial.map (algebraMap k K) T) := by
  simp [principalAffineLocalizationTensorEquiv,IsLocalization.algEquivOfAlgEquiv_eq]

/-- At tuples over the ground field, evaluating the extended denominator
is compatible with evaluation of the original principal affine chart. -/
theorem principalAffineEval_algebraicBaseChange
    (a : MvPolynomial (Fin d) k) (x : Fin d → k) (hx : eval x a ≠ 0)
    (hxK : eval ((algebraMap k K) ∘ x) (MvPolynomial.map (algebraMap k K) a) ≠ 0) :
    let b := Spec.algebraMap k (Localization.Away a)
    let r := Spec.algebraMap k K
    let v := Spec.map (CommRingCat.ofHom (principalAffineEval a x hx))
    let vK := Spec.map (CommRingCat.ofHom
      (principalAffineEval (MvPolynomial.map (algebraMap k K) a) ((algebraMap k K) ∘ x) hxK))
    vK ≫ (principalAffineBaseChangeIso (K := K) a).hom =
      cubeBaseChangedPoint r v (principalAffineEval_over a x hx) := by
  intro b r v vK
  apply pullback.hom_ext
  · rw [Category.assoc,cubeBaseChangedPoint_fst]
    simp only [principalAffineBaseChangeIso,Iso.trans_hom,Category.assoc,
      pullbackSymmetry_hom_comp_fst]
    rw [show (pullbackSpecIso k K (Localization.Away a)).symm.hom =
      (pullbackSpecIso k K (Localization.Away a)).inv from rfl, pullbackSpecIso_inv_snd]
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro T
    change principalAffineEval _ _ hxK
      (principalAffineLocalizationTensorEquiv a
        ((1 : K) ⊗ₜ[k] algebraMap _ (Localization.Away a) T)) =
      algebraMap k K (principalAffineEval a x hx (algebraMap _ (Localization.Away a) T))
    rw [principalAffineLocalizationTensorEquiv_apply_poly]
    exact (DFunLike.congr_fun (principalAffineEval_comp _ _ hxK) _).trans
      ((eval_map _ _ _).trans ((eval₂_comp (algebraMap k K) x T).symm.trans
        (congrArg (algebraMap k K)
          (DFunLike.congr_fun (principalAffineEval_comp a x hx) T).symm)))
  · rw [Category.assoc,principalAffineBaseChangeIso_hom_snd,cubeBaseChangedPoint_snd]
    exact principalAffineEval_over _ _ hxK

/-- Rational tuples for an infinite subfield detect every nonzero polynomial
with coefficients in the larger field. -/
theorem exists_eval_ne_zero_from_infinite_subfield [Infinite k] {σ : Type*}
    (F : MvPolynomial σ K) (hF : F ≠ 0) :
    ∃ x : σ → k, eval ((algebraMap k K) ∘ x) F ≠ 0 := by
  classical
  by_contra! h
  apply hF
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap k K))
    (fun _ => Set.infinite_range_of_injective (algebraMap k K).injective)
  intro x hx
  have hh : ∀ i, ∃ t : k, algebraMap k K t = x i := fun i => hx i trivial
  choose t ht using hh
  have he : (algebraMap k K) ∘ t = x := funext ht
  simp [← he,h]

#print axioms principalAffineEval_algebraicBaseChange
#print axioms exists_eval_ne_zero_from_infinite_subfield

end GonalityDensity
