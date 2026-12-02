import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Weight
import IgusaHasseLocalModuli

/-!
# Descending a simple Hasse zero from a formal test family

The Hasse coefficient commutes with base change. An integral change of Weierstrass
variables scales it by a unit. Thus a local test map on which the Hasse coefficient
has order one detects its irreducibility on the modular stalk.
-/

open AlgebraicGeometry PowerSeries WeierstrassCurve
open scoped Polynomial PowerSeries

namespace IgusaHasseLocal

/-- The coefficient of degree p−1 in the normalized formal invariant differential. -/
noncomputable def hasseCoeff {A : Type*} [CommRing A] (p : ℕ) (W : WeierstrassCurve A) : A :=
  coeff (p - 1) W.formalGroup.invariantDifferential

/-- The Hasse coefficient commutes with a map of coefficient rings. -/
theorem hasseCoeff_map {A T : Type*} [CommRing A] [CommRing T] (p : ℕ)
    (W : WeierstrassCurve A) (f : A →+* T) :
    hasseCoeff p (W.map f) = f (hasseCoeff p W) := by
  rw [hasseCoeff, hasseCoeff, WeierstrassCurve.map_formalGroup,
    FormalGroup.coeff_invariantDifferential_map]

/-- A transverse test family over a local ring detects a simple Hasse zero in the
original model, including after an integral Weierstrass change of variables. -/
theorem irreducible_hasseCoeff_of_local_test {A T : Type*} [CommRing A] [CommRing T]
    {p : ℕ} [CharP T p] (hp : p.Prime) (W : WeierstrassCurve A)
    (f : A →+* T) [IsLocalHom f] (C : WeierstrassCurve.VariableChange T)
    (h : Irreducible (hasseCoeff p (C • W.map f))) :
    Irreducible (hasseCoeff p W) := by
  apply Irreducible.of_map (f := f)
  have hc : IsUnit ((↑C.u⁻¹ : T) ^ (p - 1)) := C.u⁻¹.isUnit.pow _
  apply (irreducible_isUnit_mul hc).mp
  rw [← hasseCoeff_map p W f]
  change Irreducible ((↑C.u⁻¹ : T) ^ (p - 1) *
    coeff (p - 1) (W.map f).formalGroup.invariantDifferential)
  rw [← WeierstrassCurve.VariableChange.coeff_invariantDifferential_formalGroup_smul _ C hp]
  exact h

/-- A polynomial with a simple zero at a becomes irreducible on the test disc
under the shift to a + X. -/
theorem irreducible_aeval_disc_of_simple_root {K : Type*} [Field K]
    (P : K[X]) (a : K) (h0 : P.eval a = 0) (h1 : P.derivative.eval a ≠ 0) :
    Irreducible (Polynomial.aeval (C a + X : K⟦X⟧) P) := by
  let f := Polynomial.aeval (C a + X : K⟦X⟧) P
  have he : (Polynomial.aeval (C a + X) : K[X] →ₐ[K] K⟦X⟧) =
      (Polynomial.coeToPowerSeries.algHom K).comp (Polynomial.taylorAlgHom a) := by
    apply Polynomial.algHom_ext
    simp [add_comm]
  have hTaylor : f = (Polynomial.taylor a P : K⟦X⟧) := by
    exact DFunLike.congr_fun he P
  have hf0 : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hTaylor, Polynomial.coeff_coe,
      Polynomial.taylor_coeff_zero, h0]
  have hf1 : coeff 1 f ≠ 0 := by
    rwa [hTaylor, Polynomial.coeff_coe, Polynomial.taylor_coeff_one]
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hf0
  change Irreducible f
  rw [hv]
  have hv1 : constantCoeff v ≠ 0 := by
    rw [hv, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply] at hf1
    exact hf1
  exact (irreducible_mul_isUnit
    (PowerSeries.isUnit_iff_constantCoeff.mpr hv1.isUnit)).mpr PowerSeries.irreducible_X

end IgusaHasseLocal
