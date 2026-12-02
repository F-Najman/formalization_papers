import DensityMordellLangHypersurfaceFibre
import Mathlib.FieldTheory.Separable

/-! # A bounded simple-root equation in the generic projection field -/

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

/-- An annihilating equation on a finite generic field projection contains
a primitive factor which is a simple-root equation at the actual coordinate.
Its degree and coefficient height are bounded by those of the given
annihilating equation. -/
theorem exists_primitive_simple_root_factor_of_annihilating
    {k : Type*} [Field k] [NumberField k] {n : ℕ}
    (P : MvPolynomial (Fin (n+1)) k) (hP : P ≠ 0)
    (L : Type*) [Field L] [Algebra (FractionRing (MvPolynomial (Fin n) k)) L]
    (x : L) (hx : IsIntegral (FractionRing (MvPolynomial (Fin n) k)) x)
    (hVan : Polynomial.aeval x
      (normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) P) = 0) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    ∃ F : MvPolynomial (Fin (n+1)) k,
      ((finSuccEquiv k n) F).IsPrimitive ∧ F ∣ P ∧
      Polynomial.aeval x (normVariableMap (K := K) F) = 0 ∧
      Polynomial.aeval x (normVariableMap (K := K) F).derivative ≠ 0 ∧
      (∀ w : Fin (n+1) → ℕ, F.weightedTotalDegree w ≤ P.weightedTotalDegree w) ∧
      F.logHeight ≤ P.logHeight +
        Module.finrank ℚ k * (2 * ∑ j, P.degreeOf j : ℕ) * Real.log 2 := by
  classical
  intro K
  let f := minpoly K x
  have hf : f ≠ 0 := minpoly.ne_zero hx
  have hdiv : f ^ 1 ∣ normVariableMap (K := K) P := by
    simpa only [pow_one] using minpoly.dvd K x hVan
  obtain ⟨F,Q,hF,_,hFmap,_,_,_,_⟩ :=
    exists_primitive_models_with_degree_height k K (n := n) f (normVariableMap (K := K) P) hf
      (normVariableMap_ne_zero P hP) 1 hdiv
  have hFP : F ∣ P := by
    let E := finSuccEquiv k n
    have hdivP : f ∣ (E P).map (algebraMap (MvPolynomial (Fin n) k) K) := by
      change f ∣ normVariableMap (K := K) P
      simpa only [pow_one] using hdiv
    have hh : E F ∣ E P := hF.dvd_of_fraction_map_dvd_fraction_map (K := K)
      (hFmap.dvd.trans hdivP)
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm hh
  have hF0 : F ≠ 0 := fun h ↦ hF.ne_zero (by simp [h])
  change Associated (normVariableMap (K := K) F) f at hFmap
  have hSep : (normVariableMap (K := K) F).Separable :=
    hFmap.symm.separable (minpoly.irreducible hx).separable
  obtain ⟨G,hG⟩ := hFmap.dvd'
  have hRoot : Polynomial.aeval x (normVariableMap (K := K) F) = 0 := by
    rw [hG,map_mul,show Polynomial.aeval x f = 0 from minpoly.aeval K x,zero_mul]
  have hD1 : F ^ 1 ∣ P := by simpa only [pow_one] using hFP
  refine ⟨F,hF,hFP,hRoot,hSep.aeval_derivative_ne_zero hRoot,?_ ,?_⟩
  · intro w
    simpa only [one_mul] using weighted_degree_factor_with_multiplicity w F P 1 hF0 hP hD1
  · simpa only [Nat.cast_one,one_mul] using factor_height_with_multiplicity_le_partial_degrees F P hF0 hP hD1

end GonalityDensity

#print axioms GonalityDensity.exists_primitive_simple_root_factor_of_annihilating
