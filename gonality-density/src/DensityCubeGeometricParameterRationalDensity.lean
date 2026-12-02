import DensityCubePrincipalAffineEvalBaseChange
import TauCeti.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! # Rational points meet every nonempty principal parameter open -/

open AlgebraicGeometry CategoryTheory Limits
open MvPolynomial

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false

/-- After arbitrary field extension, each nonempty open of the principal affine
parameter scheme contains the base change of a ground-field section. -/
theorem exists_geometric_parameter_point_from_ground_field
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Infinite k] {d : ℕ}
    (a : MvPolynomial (Fin d) k) (ha : a ≠ 0)
    {U : (Spec (.of (Localization.Away (MvPolynomial.map (algebraMap k K) a))) : Scheme).Opens}
    (hU : (U : Set (Spec (.of (Localization.Away (MvPolynomial.map (algebraMap k K) a))) : Scheme)).Nonempty) :
    ∃ (v : Spec (.of k) ⟶ Spec (.of (Localization.Away a)))
      (hv : v ≫ Spec.algebraMap k (Localization.Away a) = 𝟙 _)
      (vK : Spec (.of K) ⟶ Spec (.of (Localization.Away (MvPolynomial.map (algebraMap k K) a)))),
      (vK ≫ Spec.algebraMap K (Localization.Away (MvPolynomial.map (algebraMap k K) a)) = 𝟙 _) ∧
      vK ≫ (principalAffineBaseChangeIso (K := K) a).hom =
        cubeBaseChangedPoint (Spec.algebraMap k K) v hv ∧
      vK (IsLocalRing.closedPoint K) ∈ U := by
  let R := MvPolynomial (Fin d) K
  let aK := MvPolynomial.map (algebraMap k K) a
  let R' := Localization.Away aK
  let i := Spec.algebraMap R R'
  let W := i ''ᵁ U
  have hn : (W : Set (Spec (.of R) : Scheme)).Nonempty := hU.image i
  obtain ⟨p,hp⟩ := hn
  obtain ⟨B,hB,hpB,hBW⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp W.isOpen
  obtain ⟨O,⟨r,rfl⟩,rfl⟩ := hB
  have hr : r ≠ 0 := fun h => hpB (by simp [h])
  have haK : aK ≠ 0 := fun h =>
    ha ((map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k K).injective)).mp h)
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_from_infinite_subfield (k := k) (r*aK) (mul_ne_zero hr haK)
  let xK := (algebraMap k K) ∘ x
  have he : eval xK aK ≠ 0 := by
    intro h
    exact hx (by simp [xK, h])
  have er : eval xK r ≠ 0 := by
    intro h
    exact hx (by simp [xK, h])
  have hk : eval x a ≠ 0 := by
    intro h
    exact he ((eval_map _ _ _).trans ((eval₂_comp (algebraMap k K) x a).symm.trans (by rw [h,map_zero])))
  let φ : R' →+* K := principalAffineEval aK xK he
  let vK := Spec.map (CommRingCat.ofHom φ)
  have hφ : φ.comp (algebraMap R R') = eval xK := principalAffineEval_comp _ _ _
  let v := Spec.map (CommRingCat.ofHom (principalAffineEval a x hk))
  have hv := principalAffineEval_over a x hk
  have hvK : vK ≫ Spec.algebraMap K R' = 𝟙 _ := principalAffineEval_over aK xK he
  have hbase := principalAffineEval_algebraicBaseChange (K := K) a x hk he
  have hvW : (vK ≫ i) (IsLocalRing.closedPoint K) ∈ W := hBW (by
    change (vK ≫ i) (IsLocalRing.closedPoint K) ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))
    rw [show vK ≫ i = Spec.map (CommRingCat.ofHom (eval xK)) by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]]
    exact fun h => er (by
      change eval xK r ∈ (IsLocalRing.closedPoint K).asIdeal at h
      change eval xK r ∈ IsLocalRing.maximalIdeal K at h
      rw [IsLocalRing.maximalIdeal_eq_bot] at h
      exact h))
  obtain ⟨w,hw,heq⟩ := hvW
  change i w = (vK ≫ i) (IsLocalRing.closedPoint K) at heq
  rw [Scheme.Hom.comp_apply] at heq
  have heq' := i.isOpenEmbedding.injective heq
  exact ⟨v,hv,vK,hvK,hbase,heq' ▸ hw⟩

#print axioms exists_geometric_parameter_point_from_ground_field

end GonalityDensity
