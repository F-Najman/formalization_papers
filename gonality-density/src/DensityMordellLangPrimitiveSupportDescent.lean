import DensityMordellLangWholeFibreEliminant
import DensityMordellLangPowerSliceCharpoly
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Tower

/-! # Descent of parameter support for a primitive residue equation -/

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

/-- An annihilating polynomial for an element of a finite field extension
contains every factor of its multiplication characteristic polynomial.
Taking the extension-degree power supplies all characteristic multiplicities. -/
theorem charpoly_lmul_dvd_pow_of_aeval_eq_zero {K E : Type*}
    [Field K] [Field E] [Algebra K E] [Module.Finite K E]
    (x : E) (g : K[X]) (hg : Polynomial.aeval x g = 0) :
    (Algebra.lmul K E x).charpoly ∣ g ^ Module.finrank K E := by
  let A := IntermediateField.adjoin K ({x} : Set E)
  let pb := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K x)
  let : Module.Finite K A := pb.finite
  let : Module.Finite A E := Module.Finite.right K A E
  let b := Module.finBasis A E
  have hc := charpoly_lmul_algebraMap_of_basis (K := K) b pb.gen
  have hx : algebraMap A E pb.gen = x := IntermediateField.AdjoinSimple.algebraMap_gen K x
  have hm : (Algebra.lmul K A pb.gen).charpoly = minpoly K x :=
    pb.charpoly_lmul_gen.trans (IntermediateField.minpoly_gen K x)
  rw [hx, hm, Fintype.card_fin] at hc
  have hdiv : minpoly K x ∣ g := minpoly.dvd K x hg
  have hpos : 1 ≤ Module.finrank K A := Module.finrank_pos
  have hsize : Module.finrank A E ≤ Module.finrank K E := by
    rw [← Module.finrank_mul_finrank K A E]
    simpa only [one_mul] using Nat.mul_le_mul_right (Module.finrank A E) hpos
  rw [hc]
  exact (pow_dvd_pow_of_dvd hdiv _).trans (pow_dvd_pow _ hsize)

variable {k K E : Type*} [Field k] [Field K] [Field E] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K]
    [IsFractionRing (MvPolynomial (Fin n) k) K]
    [Algebra K E] [Module.Finite K E]

/-- If a concrete polynomial annihilates the retained residue coordinate,
the primitive model of its multiplication characteristic polynomial
divides a power of that polynomial over the original parameter ring. -/
theorem primitive_residue_dvd_annihilating_power
    (x : E) (F G : MvPolynomial (Fin (n+1)) k)
    (hF : ((finSuccEquiv k n) F).IsPrimitive)
    (hχ : Associated (normVariableMap (K := K) F) (Algebra.lmul K E x).charpoly)
    (hG : Polynomial.aeval x (normVariableMap (K := K) G) = 0) :
    F ∣ G ^ Module.finrank K E := by
  let e := finSuccEquiv k n
  let φ := algebraMap (MvPolynomial (Fin n) k) K
  have h := hχ.dvd.trans (charpoly_lmul_dvd_pow_of_aeval_eq_zero x _ hG)
  have hc : (e F).map φ ∣ (e (G ^ Module.finrank K E)).map φ := by
    change normVariableMap (K := K) F ∣ normVariableMap (K := K) (G ^ Module.finrank K E)
    rw [map_pow]
    exact h
  have hd : e F ∣ e (G ^ Module.finrank K E) :=
    hF.dvd_of_fraction_map_dvd_fraction_map (K := K) hc
  simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hd

/-- A primitive residue equation uses only variables used by any nonzero
annihilating polynomial for the same retained coordinate. -/
theorem primitive_residue_vars_subset_of_annihilating
    (x : E) (F G : MvPolynomial (Fin (n+1)) k)
    (hF : ((finSuccEquiv k n) F).IsPrimitive)
    (hχ : Associated (normVariableMap (K := K) F) (Algebra.lmul K E x).charpoly)
    (hG₀ : G ≠ 0) (hG : Polynomial.aeval x (normVariableMap (K := K) G) = 0) :
    F.vars ⊆ G.vars := by
  classical
  have hd := primitive_residue_dvd_annihilating_power x F G hF hχ hG
  have hnF : F ≠ 0 := fun hz ↦ hF.ne_zero (by simp [hz])
  intro i hi
  by_contra hg
  have hg0 : G.degreeOf i = 0 := by
    by_contra hg0
    exact hg (mem_vars_iff_degreeOf_ne_zero.mpr hg0)
  have hpow : (G ^ Module.finrank K E).degreeOf i = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa only [hg0, mul_zero] using degreeOf_pow_le i G (Module.finrank K E)
  have hh := weighted_degree_factor_with_multiplicity (Pi.single i 1)
    F (G ^ Module.finrank K E) 1 hnF (pow_ne_zero _ hG₀) (by simpa using hd)
  rw [one_mul, weightedTotalDegree_piSingle, weightedTotalDegree_piSingle, hpow] at hh
  exact (mem_vars_iff_degreeOf_ne_zero.mp hi) (Nat.eq_zero_of_le_zero hh)

/-- If an explicit annihilator is written with a subset of the full
variables, the primitive residue equation is itself obtained by renaming
a polynomial in that same subset. Include the retained variable in the
embedding when it occurs in the annihilator. -/
theorem exists_primitive_residue_rename_of_annihilating
    {τ : Type*} (e : τ ↪ Fin (n+1)) (x : E)
    (F : MvPolynomial (Fin (n+1)) k) (G : MvPolynomial τ k)
    (hF : ((finSuccEquiv k n) F).IsPrimitive)
    (hχ : Associated (normVariableMap (K := K) F) (Algebra.lmul K E x).charpoly)
    (hG₀ : G ≠ 0)
    (hG : Polynomial.aeval x (normVariableMap (K := K) (rename e G)) = 0) :
    ∃ F₀ : MvPolynomial τ k, rename e F₀ = F := by
  classical
  have hG₀' := (map_ne_zero_iff _ (rename_injective _ e.injective)).mpr hG₀
  have hs := primitive_residue_vars_subset_of_annihilating x F (rename e G) hF hχ hG₀' hG
  apply exists_rename_eq_of_vars_subset_range F e e.injective
  intro i hi
  obtain ⟨j, _, hj⟩ := mem_vars_rename e G (hs hi)
  exact ⟨j, hj⟩

end GonalityDensity

#print axioms GonalityDensity.charpoly_lmul_dvd_pow_of_aeval_eq_zero
#print axioms GonalityDensity.primitive_residue_dvd_annihilating_power
#print axioms GonalityDensity.primitive_residue_vars_subset_of_annihilating
#print axioms GonalityDensity.exists_primitive_residue_rename_of_annihilating
