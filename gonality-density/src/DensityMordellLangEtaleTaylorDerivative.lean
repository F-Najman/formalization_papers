import DensityMordellLangEtaleFormalExpansion

/-!
# The étale formal expansion respects partial derivatives

The coordinate identities identify the two derivations on the
polynomial subalgebra. Formal unramifiedness identifies them on
the whole chart.
-/

open MvPolynomial

namespace GonalityDensity

noncomputable section

variable {k σ A F : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable [CommRing F] [Algebra k F]
variable [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
variable [Algebra.FormallyEtale (MvPolynomial σ k) A]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Usual formal differentiation commutes with the chart expansion in
each coordinate direction. -/
theorem etaleFormalExpansion_pderiv (φ : A →ₐ[k] F)
    (τ : A →ₐ[k] MvPowerSeries σ F) (hτ : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (i : σ) (a : A) :
    MvPowerSeries.pderiv i (τ a) = τ (etaleCoordinateDerivation (k := k) i a) := by
  classical
  let R := MvPolynomial σ k
  let S := MvPowerSeries σ F
  let T (j : σ) := MvPowerSeries.C (φ (etaleCoordinate (k := k) j)) + MvPowerSeries.X j
  let ζ : R →ₐ[k] S := aeval T
  let : Algebra R S := ζ.toRingHom.toAlgebra
  have hζ : τ.toRingHom.comp (algebraMap R A) = ζ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change τ (algebraMap R A (MvPolynomial.C c)) = ζ (MvPolynomial.C c)
      rw [show algebraMap R A (MvPolynomial.C c) = algebraMap k A c from
        (IsScalarTower.algebraMap_apply k R A c).symm, τ.commutes]
      exact (MvPolynomial.aeval_C _ _).symm
    · intro j
      change τ (etaleCoordinate (k := k) j) = ζ (X j)
      exact (hτ j).trans (MvPolynomial.aeval_X T j).symm
  let ψ : A →ₐ[R] S := {
    toRingHom := τ.toRingHom
    commutes' r := DFunLike.congr_fun hζ r }
  let D := etaleCoordinateDerivation (k := k) (A := A) i
  let E : Derivation F S S := MvPowerSeries.pderiv i
  have hCoord (j : σ) : E (τ (etaleCoordinate (k := k) j)) =
      τ (D (etaleCoordinate (k := k) j)) := by
    rw [hτ, map_add, show D (etaleCoordinate (k := k) j) = (if i = j then 1 else 0) from
      etaleCoordinateDerivation_coordinate i j]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, map_one]
      change MvPowerSeries.pderiv i _ + MvPowerSeries.pderiv i (MvPowerSeries.X i) = _
      rw [MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_X_self, zero_add]
    · rw [ite_eq_right h, map_zero]
      change MvPowerSeries.pderiv i _ + MvPowerSeries.pderiv i (MvPowerSeries.X j) = _
      rw [MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_X_of_ne (Ne.symm h), zero_add]
  have hBase (p : R) : E (τ (algebraMap R A p)) = τ (D (algebraMap R A p)) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show algebraMap R A (MvPolynomial.C c) = algebraMap k A c from
        (IsScalarTower.algebraMap_apply k R A c).symm, τ.commutes, D.map_algebraMap,
        map_zero, MvPowerSeries.algebraMap_apply]
      exact MvPowerSeries.pderiv_C
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, hp]
      exact congrArg₂ (· + ·) (congrArg (τ (algebraMap R A p) * ·) (hCoord j)) rfl
  exact Derivation.apply_algHom_eq_of_formallyUnramified ψ (δ := D) (δ' := E)
    (fun r => (congrArg E (ψ.commutes r)).symm.trans (hBase r)) a

end
end GonalityDensity

#print axioms GonalityDensity.etaleFormalExpansion_pderiv
