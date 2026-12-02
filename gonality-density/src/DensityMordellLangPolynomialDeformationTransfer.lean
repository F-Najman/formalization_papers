import DensityMordellLangLocalCompletionCharpoly
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! # Specializing a generic polynomial cut quotient -/

namespace GonalityDensity

open scoped Polynomial TensorProduct
open Polynomial

private theorem lmul_charpoly_eq_of_algEquiv {K A B : Type*} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Module.Finite K A] [Module.Finite K B] (e : A ≃ₐ[K] B) (x : A) :
    (Algebra.lmul K B (e x)).charpoly = (Algebra.lmul K A x).charpoly := by
  have he : e.toLinearEquiv.conj (Algebra.lmul K A x) = Algebra.lmul K B (e x) := by
    ext z
    simp only [LinearEquiv.conj_apply_apply, AlgEquiv.toLinearEquiv_apply]
    change e (x * e.symm z) = e x * z
    rw [map_mul, e.apply_symm_apply]
  rw [← he, LinearEquiv.charpoly_conj]

private theorem deformationParameterMap_map {k E S : Type*}
    [CommRing k] [CommRing E] [CommRing S] [Algebra k E] [Algebra k S] [Algebra E S]
    [IsScalarTower k E S] (t : E) (D : Polynomial (Polynomial k)) :
    (deformationParameterMap t D).map (algebraMap E S) =
      deformationParameterMap (algebraMap E S t) D := by
  let L := (Polynomial.mapRingHom (algebraMap E S)).comp (deformationParameterMap (k := k) t)
  let T := deformationParameterMap (k := k) (algebraMap E S t)
  have he : L = T := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [L, T, RingHom.comp_apply, deformationParameterMap, coe_eval₂RingHom, eval₂_C,
        coe_mapRingHom, Polynomial.map_map, ← IsScalarTower.algebraMap_eq k E S]
    · simp [L, T, deformationParameterMap]
  exact DFunLike.congr_fun he D

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The generic cut quotient controls every finite local special fibre whose
classes lift from the global affine algebra. -/
theorem whole_local_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
    {k σ ι L : Type*} [Field k] [CommRing L]
    [Algebra k[X] L] [Algebra k L] [IsScalarTower k k[X] L] (g : ι → MvPolynomial σ k[X]) (v : σ)
    [Module.Finite (FractionRing k[X]) (MvPolynomial σ (FractionRing k[X]) ⧸
      Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] (FractionRing k[X])) (g j))))]
    [Module.Finite k (L ⧸ deformationFibreIdeal k L)] :
    let E := FractionRing k[X]
    let I := Ideal.span (Set.range g)
    let B := MvPolynomial σ k[X] ⧸ I
    let J := deformationFibreIdeal k L
    let IE := Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] E) (g j)))
    let z := Ideal.Quotient.mk I (MvPolynomial.X v)
    ∀ φ : B →ₐ[k[X]] L, Function.Surjective (Ideal.Quotient.mk J ∘ φ) →
    (Function.Injective fun l : L ↦ (X : k[X]) • l) →
    ∀ D : Polynomial (Polynomial k), D ≠ 0 →
      (Algebra.lmul E (MvPolynomial σ E ⧸ IE) (Ideal.Quotient.mk IE (MvPolynomial.X v))).charpoly ∣
        deformationParameterMap (algebraMap k[X] E X) D →
      D.trailingCoeff ≠ 0 ∧
        (Algebra.lmul k (L ⧸ J) (Ideal.Quotient.mk J (φ z))).charpoly ∣ D.trailingCoeff := by
  classical
  intro E I B J IE z φ hφ hreg D hD hdiv
  let : Field E := inferInstanceAs (Field (FractionRing k[X]))
  let : CommRing B := inferInstanceAs (CommRing (MvPolynomial σ k[X] ⧸ I))
  let : Algebra k[X] B := inferInstanceAs (Algebra k[X] (MvPolynomial σ k[X] ⧸ I))
  let Rhat := AdicCompletion (Ideal.span {(X : k[X])}) k[X]
  let S := FractionRing Rhat
  let t := AdicCompletion.of (Ideal.span {(X : k[X])}) k[X] X
  have hinj : Function.Injective (algebraMap Rhat S) := IsFractionRing.injective Rhat S
  let : FaithfulSMul k[X] Rhat := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (deformationParameter_algebraMap_injective k)
  let : Algebra E S := FractionRing.liftAlgebra k[X] S
  let : IsScalarTower k[X] E S := FractionRing.isScalarTower_liftAlgebra k[X] S
  have hIE : I.map (MvPolynomial.map (algebraMap k[X] E)) = IE := by
    change (Ideal.span (Set.range g)).map _ = _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  let e := (I.tensorQuotientMvPolynomialEquiv (B := E)).trans (Ideal.quotientEquivAlgOfEq E hIE)
  let x : E ⊗[k[X]] B := (1 : E) ⊗ₜ[k[X]] z
  let : Module.Finite E (E ⊗[k[X]] B) := Module.Finite.equiv e.symm.toLinearEquiv
  have hex : e x = Ideal.Quotient.mk IE (MvPolynomial.X v) := by
    dsimp only [e, x, z]
    rw [AlgEquiv.trans_apply, Ideal.tensorQuotientMvPolynomialEquiv_tmul, one_smul,
      MvPolynomial.map_X, Ideal.quotientEquivAlgOfEq_mk]
  have hχ : (Algebra.lmul E (E ⊗[k[X]] B) x).charpoly ∣ deformationParameterMap (algebraMap k[X] E X) D := by
    rw [← lmul_charpoly_eq_of_algEquiv e x, hex]
    exact hdiv
  let eS := Algebra.TensorProduct.cancelBaseChange k[X] E S S B
  let : Module.Finite S (S ⊗[k[X]] B) := Module.Finite.equiv eS.toLinearEquiv
  have hχS := Polynomial.map_dvd (algebraMap E S) hχ
  rw [← fibre_charpoly_baseChange, deformationParameterMap_map] at hχS
  have hexS : eS ((1 : S) ⊗ₜ[E] x) = (1 : S) ⊗ₜ[k[X]] z := by
    simp [eS, x]
  have hχS' : (Algebra.lmul S (S ⊗[k[X]] B) ((1 : S) ⊗ₜ[k[X]] z)).charpoly ∣
      (deformationParameterMap t D).map (algebraMap Rhat S) := by
    rw [← hexS, lmul_charpoly_eq_of_algEquiv eS, deformationParameterMap_map]
    have hX : algebraMap E S (algebraMap k[X] E X) = algebraMap Rhat S t := by
      exact (IsScalarTower.algebraMap_apply k[X] E S X).symm.trans
        (IsScalarTower.algebraMap_apply k[X] Rhat S X)
    rwa [hX] at hχS
  exact whole_local_charpoly_dvd_first_deformation_coefficient k φ hφ hreg hinj D hD z hχS'

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Over the fraction field of the parameter polynomial ring, an eliminant divisible by the
generic cut quotient's coordinate characteristic polynomial specializes to one divisible by
the whole special-fibre characteristic polynomial. The special fibre is taken from the very
same affine quotient, and specialization keeps the first nonzero coefficient in the parameter. -/
theorem whole_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
    {k σ ι : Type*} [Field k] (g : ι → MvPolynomial σ k[X]) (v : σ)
    [Module.Finite (FractionRing k[X]) (MvPolynomial σ (FractionRing k[X]) ⧸
      Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] (FractionRing k[X])) (g j))))]
    [Module.Finite k ((MvPolynomial σ k[X] ⧸ Ideal.span (Set.range g)) ⧸
      deformationFibreIdeal k (MvPolynomial σ k[X] ⧸ Ideal.span (Set.range g)))] :
    let E := FractionRing k[X]
    let I := Ideal.span (Set.range g)
    let B := MvPolynomial σ k[X] ⧸ I
    let J := deformationFibreIdeal k B
    let IE := Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] E) (g j)))
    let z := Ideal.Quotient.mk I (MvPolynomial.X v)
    (Function.Injective fun b : B ↦ (X : k[X]) • b) →
    ∀ D : Polynomial (Polynomial k), D ≠ 0 →
      (Algebra.lmul E (MvPolynomial σ E ⧸ IE) (Ideal.Quotient.mk IE (MvPolynomial.X v))).charpoly ∣
        deformationParameterMap (algebraMap k[X] E X) D →
      D.trailingCoeff ≠ 0 ∧
        (Algebra.lmul k (B ⧸ J) (Ideal.Quotient.mk J z)).charpoly ∣ D.trailingCoeff := by
  intro E I B J IE z hreg D hD hdiv
  let : CommRing B := inferInstanceAs (CommRing (MvPolynomial σ k[X] ⧸ I))
  let : Algebra k B := inferInstanceAs (Algebra k (MvPolynomial σ k[X] ⧸ I))
  let : Algebra k[X] B := inferInstanceAs (Algebra k[X] (MvPolynomial σ k[X] ⧸ I))
  let : IsScalarTower k k[X] B := inferInstanceAs (IsScalarTower k k[X] (MvPolynomial σ k[X] ⧸ I))
  let : Module.Finite k (B ⧸ J) := inferInstanceAs
    (Module.Finite k ((MvPolynomial σ k[X] ⧸ Ideal.span (Set.range g)) ⧸
      deformationFibreIdeal k (MvPolynomial σ k[X] ⧸ Ideal.span (Set.range g))))
  let φ : B →ₐ[k[X]] B := AlgHom.id k[X] B
  have hφ : Function.Surjective (Ideal.Quotient.mk J ∘ φ) := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hz⟩
  exact whole_local_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
    (L := B) g v φ hφ hreg D hD hdiv

end GonalityDensity

#print axioms GonalityDensity.whole_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts

#print axioms GonalityDensity.whole_local_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
