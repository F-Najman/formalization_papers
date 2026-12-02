import DensityMordellLangComponentMultiplicity
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! # Characteristic factors under one-parameter specialization -/

namespace GonalityDensity

open scoped Polynomial TensorProduct
open Polynomial

/-- The characteristic polynomial of multiplication in a finite free algebra commutes
with scalar extension. -/
theorem fibre_charpoly_baseChange {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] (S : Type*) [CommRing S] [Algebra R S] (x : A) :
    (Algebra.lmul S (S ⊗[R] A) (1 ⊗ₜ[R] x)).charpoly =
      (Algebra.lmul R A x).charpoly.map (algebraMap R S) := by
  rw [← Algebra.baseChange_lmul, LinearMap.charpoly_baseChange]

/-- View the two-variable polynomial `D(t,Y)` as a polynomial in `Y` after
assigning `t` an element of the coefficient algebra. -/
noncomputable def deformationParameterMap {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (t : R) : Polynomial (Polynomial k) →+* Polynomial R :=
  eval₂RingHom (Polynomial.mapRingHom (algebraMap k R)) (C t)

private theorem deformationParameterMap_reduce {k R E : Type*}
    [CommRing k] [CommRing R] [CommRing E]
    [Algebra k R] [Algebra k E] (red : R →ₐ[k] E) (t : R) (ht : red t = 0)
    (Q : Polynomial (Polynomial k)) :
    (deformationParameterMap t Q).map red.toRingHom =
      Q.constantCoeff.map (algebraMap k E) := by
  let L := (Polynomial.mapRingHom red.toRingHom).comp (deformationParameterMap (k := k) t)
  let T := (Polynomial.mapRingHom (algebraMap k E)).comp Polynomial.constantCoeff
  have he : L = T := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [L, T, RingHom.comp_apply, deformationParameterMap, coe_eval₂RingHom, eval₂_C,
        coe_mapRingHom, Polynomial.map_map]
      have h : red.toRingHom.comp (algebraMap k R) = algebraMap k E := by
        ext z
        exact red.commutes z
      rw [h]
      simp [Polynomial.constantCoeff]
    · simp [L, T, deformationParameterMap, ht]
  exact DFunLike.congr_fun he Q

/-- After removing the common deformation parameter from a determinant in `k[Y][t]`,
any monic generic characteristic factor over an injective coefficient extension descends
to the coefficient ring and divides the reduction of the first nonzero coefficient.
The reduction map may be taken from a henselian local coefficient ring. -/
theorem first_deformation_coefficient_dvd_of_monic
    {k R S E : Type*} [Field k] [CommRing R] [Field S] [Field E]
    [Algebra k R] [Algebra k E] [Algebra R S]
    (red : R →ₐ[k] E) (t : R) (ht0 : red t = 0)
    (hinj : Function.Injective (algebraMap R S)) (ht : algebraMap R S t ≠ 0)
    (D : Polynomial (Polynomial k)) (hD : D ≠ 0) (p : Polynomial R) (hp : p.Monic)
    (hdiv : p.map (algebraMap R S) ∣ (deformationParameterMap t D).map (algebraMap R S)) :
    D.trailingCoeff ≠ 0 ∧ p.map red.toRingHom ∣ D.trailingCoeff.map (algebraMap k E) := by
  obtain ⟨Q, hQ⟩ : (X : Polynomial (Polynomial k)) ^ D.natTrailingDegree ∣ D :=
    X_pow_dvd_iff.mpr (fun _ hj ↦ coeff_eq_zero_of_lt_natTrailingDegree hj)
  have hc : D.trailingCoeff = Q.constantCoeff := by
    dsimp only [trailingCoeff]
    conv_lhs => congr; rw [hQ]
    rw [coeff_X_pow_mul']
    simp
  have hgeneric : p.map (algebraMap R S) ∣ (deformationParameterMap t Q).map (algebraMap R S) := by
    rw [hQ, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow] at hdiv
    have hc : (deformationParameterMap t (X : Polynomial (Polynomial k))).map (algebraMap R S) =
        C (algebraMap R S t) := by simp [deformationParameterMap]
    rw [hc] at hdiv
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.mpr ht).map C |>.pow _)).mp hdiv
  have hR : p ∣ deformationParameterMap t Q := (Polynomial.map_dvd_map _ hinj hp).mp hgeneric
  refine ⟨trailingCoeff_ne_zero.mpr hD, ?_⟩
  have h := map_dvd (Polynomial.mapRingHom red.toRingHom) hR
  change p.map red.toRingHom ∣ (deformationParameterMap t Q).map red.toRingHom at h
  rw [deformationParameterMap_reduce red t ht0, ← hc] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The residue characteristic polynomial at any maximal ideal of the special fibre
divides the first nonzero deformation coefficient with its full local intersection length.
The finite free algebra may be an individual summand of the deformation over a local
coefficient extension. -/
theorem residue_charpoly_pow_dvd_first_deformation_coefficient
    {k R S E A : Type*} [Field k] [CommRing R] [Field S] [Field E]
    [CommRing A] [Algebra k R] [Algebra k E] [Algebra R S] [Algebra R A]
    [Module.Free R A] [Module.Finite R A]
    (red : R →ₐ[k] E) [Algebra R E] (hred : algebraMap R E = red.toRingHom)
    (t : R) (ht0 : red t = 0)
    (hinj : Function.Injective (algebraMap R S)) (ht : algebraMap R S t ≠ 0)
    (D : Polynomial (Polynomial k)) (hD : D ≠ 0) (x : A)
    (hdiv : (Algebra.lmul S (S ⊗[R] A) (1 ⊗ₜ[R] x)).charpoly ∣
      (deformationParameterMap t D).map (algebraMap R S))
    (q : Ideal (E ⊗[R] A)) [q.IsMaximal] :
    D.trailingCoeff ≠ 0 ∧
      (Algebra.lsmul E E ((E ⊗[R] A) ⧸ q) ((1 : E) ⊗ₜ[R] x)).charpoly ^
        (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat ∣
      D.trailingCoeff.map (algebraMap k E) := by
  rw [fibre_charpoly_baseChange] at hdiv
  obtain ⟨hn, hspecial⟩ := first_deformation_coefficient_dvd_of_monic red t ht0 hinj ht D hD
    (Algebra.lmul R A x).charpoly (LinearMap.charpoly_monic _) hdiv
  rw [← hred, ← fibre_charpoly_baseChange] at hspecial
  refine ⟨hn, ?_⟩
  exact (residue_charpoly_pow_localLength_dvd E (E ⊗[R] A) q (1 ⊗ₜ[R] x)).trans hspecial

end GonalityDensity

#print axioms GonalityDensity.residue_charpoly_pow_dvd_first_deformation_coefficient
