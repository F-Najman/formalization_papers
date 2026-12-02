import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Tate elliptic curve on the punctured formal disk

Over any coefficient ring the Weierstrass Tate family is elliptic after inverting
the formal parameter. Its actual reciprocal `j`-invariant is the integral Tate
power series. The values `j` and `j-1728` are units on the punctured disk.
-/

open TauCeti PowerSeries WeierstrassCurve
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (R : Type*) [CommRing R]

abbrev PuncturedTateDisk := Localization.Away (X : R⟦X⟧)

private abbrev tatePuncturedMap : ℤ⟦X⟧ →+* PuncturedTateDisk R :=
  (algebraMap R⟦X⟧ (PuncturedTateDisk R)).comp (PowerSeries.map (Int.castRingHom R))

/-- The Tate curve over the Laurent-capable ring obtained by inverting `q`. -/
abbrev puncturedTateCurve : WeierstrassCurve (PuncturedTateDisk R) := tateCurve.map (tatePuncturedMap R)

instance puncturedTateCurve_elliptic : (puncturedTateCurve R).IsElliptic := by
  obtain ⟨u, _, hu, huΔ⟩ := exists_tateCurve_Δ_eq_X_mul
  refine ⟨?_⟩
  change IsUnit (tateCurve.map (tatePuncturedMap R)).Δ
  rw [map_Δ, huΔ, map_mul]
  refine IsUnit.mul ?_ (hu.map (tatePuncturedMap R))
  simpa only [tatePuncturedMap, RingHom.comp_apply, PowerSeries.map_X] using
    IsLocalization.Away.algebraMap_isUnit (S := PuncturedTateDisk R) (X : R⟦X⟧)

private abbrev reciprocalSeries : R⟦X⟧ := PowerSeries.map (Int.castRingHom R) tateReciprocalJ

/-- The analytic-looking reciprocal Tate series is the inverse of `j` in the actual
ring of the punctured formal disk, including in mixed characteristic. -/
theorem puncturedTateCurve_j_mul_reciprocal :
    (puncturedTateCurve R).j * algebraMap R⟦X⟧ (PuncturedTateDisk R) (reciprocalSeries R) = 1 := by
  let W := puncturedTateCurve R
  have hj : algebraMap R⟦X⟧ (PuncturedTateDisk R) (reciprocalSeries R) * W.c₄ ^ 3 = W.Δ := by
    change (tatePuncturedMap R) tateReciprocalJ * (tateCurve.map (tatePuncturedMap R)).c₄ ^ 3 =
      (tateCurve.map (tatePuncturedMap R)).Δ
    rw [map_c₄, map_Δ]
    simpa only [map_mul, map_pow] using
      congrArg (tatePuncturedMap R) tateReciprocalJ_mul_c₄_pow_three
  change W.j * _ = 1
  rw [WeierstrassCurve.j, mul_assoc, mul_comm (W.c₄ ^ 3), hj, ← coe_Δ']
  exact Units.inv_mul W.Δ'

theorem puncturedTateCurve_j_isUnit : IsUnit (puncturedTateCurve R).j :=
  isUnit_iff_exists_inv.mpr ⟨_, puncturedTateCurve_j_mul_reciprocal R⟩

/-- The image of the punctured Tate chart lies in the open j-line away from both
exceptional geometric automorphism values. -/
theorem puncturedTateCurve_j_sub_1728_isUnit : IsUnit ((puncturedTateCurve R).j - 1728) := by
  let W := puncturedTateCurve R
  let r := reciprocalSeries R
  have hr : constantCoeff r = 0 := by
    change constantCoeff (PowerSeries.map (Int.castRingHom R) tateReciprocalJ) = 0
    rw [PowerSeries.constantCoeff_map, constantCoeff_tateReciprocalJ, map_zero]
  have h₁ : IsUnit (1 - 1728 * r) := by
    apply isUnit_iff_constantCoeff.mpr
    simp [hr]
  let g := algebraMap R⟦X⟧ (PuncturedTateDisk R)
  have hfactor : W.j * g (1 - 1728 * r) = W.j - 1728 := by
    rw [map_sub, map_mul, map_one, map_ofNat, mul_sub, mul_one, mul_left_comm,
      show W.j * g r = 1 from puncturedTateCurve_j_mul_reciprocal R, mul_one]
  rw [← hfactor]
  exact (puncturedTateCurve_j_isUnit R).mul (h₁.map g)

#print axioms puncturedTateCurve_elliptic
#print axioms puncturedTateCurve_j_mul_reciprocal
#print axioms puncturedTateCurve_j_sub_1728_isUnit

end
end NajmanSupersingular.YOneModel
